// Emit the account constants, frozen opcode table and assignment
// inventory used by the marker preservation check. Parse Go as data.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
)

func text(n ast.Node) string {
	var out bytes.Buffer
	if err := format.Node(&out, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return out.String()
}

func main() {
	if len(os.Args) != 2 {
		panic("expected selected node directory")
	}
	root := os.Args[1]
	var calls []string
	values := map[string]string{}
	var forbidden []string
	for _, dir := range []string{"core", "core/ghosttree", "core/ghostpriv", "core/vm", "core/types", "params/ghost", "consensus/randomx"} {
		files, err := filepath.Glob(filepath.Join(root, dir, "*.go"))
		if err != nil || len(files) == 0 {
			panic("missing package: " + dir)
		}
		for _, path := range files {
			if strings.HasSuffix(path, "_test.go") {
				continue
			}
			file, err := parser.ParseFile(token.NewFileSet(), path, nil, 0)
			if err != nil {
				panic(err)
			}
			for _, decl := range file.Decls {
				fn, ok := decl.(*ast.FuncDecl)
				if ok {
					ast.Inspect(fn, func(n ast.Node) bool {
						call, found := n.(*ast.CallExpr)
						if !found {
							return true
						}
						sel, found := call.Fun.(*ast.SelectorExpr)
						if found && sel.Sel.Name == "SetState" {
							if len(call.Args) != 3 {
								panic("review assignment arguments")
							}
							calls = append(calls, dir+"/"+filepath.Base(path)+" "+fn.Name.Name+" "+text(call))
						}
						return true
					})
					continue
				}
				ast.Inspect(decl, func(n ast.Node) bool {
					if call, isCall := n.(*ast.CallExpr); isCall {
						if sel, ok := call.Fun.(*ast.SelectorExpr); ok && sel.Sel.Name == "SetState" {
							panic("review assignment outside function")
						}
					}
					v, ok := n.(*ast.ValueSpec)
					if !ok || len(v.Names) != 1 || len(v.Values) != 1 {
						return true
					}
					name := v.Names[0].Name
					if (dir == "params/ghost" || dir == "core/types") && strings.HasSuffix(name, "Account") {
						values[name] = text(v.Values[0])
					}
					if dir == "core/ghosttree" && strings.HasPrefix(name, "Tag") {
						values[name] = text(v.Values[0])
					}
					if dir == "core/vm" {
						if name == "FrozenOpcodes" {
							for _, elt := range v.Values[0].(*ast.CompositeLit).Elts {
								forbidden = append(forbidden, text(elt))
							}
						}
						if v.Type != nil && text(v.Type) == "OpCode" {
							values[name] = text(v.Values[0])
						}
					}
					return true
				})
			}
		}
	}
	sort.Strings(calls)
	fmt.Println("-- Direct SetState call sites in the selected packages.")
	for _, call := range calls {
		fmt.Println("--", call)
	}
	fmt.Printf("import MarkerStep\n\nnamespace Ghost.Writes\nopen Spend\n\ndef sites : Nat := %d\n", len(calls))
	address := regexp.MustCompile(`^common\.HexToAddress\("(0x[0-9a-fA-F]{40})"\)$`)
	for _, name := range []string{"CoinTreeAccount", "DataTreeAccount", "CoinMarkerAccount", "DataMarkerAccount", "PrivTotalsAccount", "EscrowAccount", "GhostKeyRegistryAccount", "PolicyRegistryAccount"} {
		match := address.FindStringSubmatch(values[name])
		if match == nil {
			panic("review account " + name)
		}
		fmt.Printf("def node%s : Address := %s\n", name, match[1])
	}
	opcode := func(name string) string {
		v := values[name]
		if !regexp.MustCompile(`^0x[0-9a-fA-F]{2}$`).MatchString(v) {
			panic("review opcode " + name)
		}
		return v
	}
	var blocked []string
	for _, name := range forbidden {
		blocked = append(blocked, opcode(name))
	}
	fmt.Printf("def blocked : List Nat := [%s]\n", strings.Join(blocked, ", "))
	for _, name := range []string{"SSTORE", "CALLCODE", "DELEGATECALL", "CREATE", "CREATE2", "SELFDESTRUCT"} {
		fmt.Printf("def code%s : Nat := %s\n", name, opcode(name))
	}
	for _, name := range []string{"TagCoinMarkerSetSlot", "TagMarkerSetSlot", "TagBlockLookupSlot"} {
		tag, err := strconv.Unquote(values[name])
		if err != nil || len(tag) == 0 || len(tag) > 255 {
			panic("review metadata tag " + name)
		}
		parts := []string{strconv.Itoa(len(tag))}
		for _, v := range []byte(tag) {
			parts = append(parts, strconv.Itoa(int(v)))
		}
		fmt.Printf("def node%s : List Nat := [%s]\n", name, strings.Join(parts, ", "))
	}
	fmt.Println("\nend Ghost.Writes")
}
