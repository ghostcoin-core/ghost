// Read only the declarations consumed by the counter projection.
// Preserve statement order and the complete shape of each condition.
package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"strings"
)

func text(n ast.Node) string {
	var b bytes.Buffer
	if err := format.Node(&b, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(b.String()), " ")
}

func main() {
	names := strings.Fields("Int SetBytes SetBytes32 Bytes32 Add AddOverflow Sub Lt Gt Slot DataReserve " +
		"SlotTotalIn SlotTotalOut SlotTotalEscrow PrivTotalsAccount " +
		"TotalEscrow Totals Hidden addTotal subTotal readAmount " +
		"OpenEscrowSlot RecommitEscrowSlot PayEscrowSlot DebitEscrowSlot CloseEscrowSlot " +
		"appendCommit ApplyDataCommit checkRevealFields applyCheckedReveal checkDataReveal " +
		"ApplyDataReveal CheckPolicyReveal checkPolicyReveal ApplyPolicyReveal")
	picked := make(map[string][]string)
	for _, name := range names {
		picked[name] = nil
	}
	record := func(name string, lines []string) {
		if before, wanted := picked[name]; wanted {
			if before != nil {
				panic("duplicate counter declaration: " + name)
			}
			picked[name] = lines
		}
	}
	for _, filename := range os.Args[1:] {
		f, err := parser.ParseFile(token.NewFileSet(), filename, nil, parser.SkipObjectResolution)
		if err != nil {
			panic(err)
		}
		for _, decl := range f.Decls {
			switch d := decl.(type) {
			case *ast.GenDecl:
				for _, spec := range d.Specs {
					switch s := spec.(type) {
					case *ast.TypeSpec:
						record(s.Name.Name, []string{text(s)})
					case *ast.ValueSpec:
						if len(s.Names) == 1 {
							record(s.Names[0].Name, []string{d.Tok.String(), text(s)})
						}
					}
				}
			case *ast.FuncDecl:
				name := d.Name.Name
				if _, wanted := picked[name]; !wanted {
					continue
				}
				receiver := ""
				if d.Recv != nil {
					if len(d.Recv.List) != 1 || len(d.Recv.List[0].Names) != 1 {
						panic("unexpected receiver")
					}
					r := d.Recv.List[0]
					receiver = r.Names[0].Name + " " + text(r.Type)
				}
				lines := []string{receiver, text(d.Type)}
				for _, stmt := range d.Body.List {
					lines = append(lines, text(stmt))
				}
				record(name, lines)
			}
		}
	}
	for name, lines := range picked {
		if lines == nil {
			panic(fmt.Sprintf("missing counter declaration %s", name))
		}
	}
	if err := json.NewEncoder(os.Stdout).Encode(picked); err != nil {
		panic(err)
	}
}
