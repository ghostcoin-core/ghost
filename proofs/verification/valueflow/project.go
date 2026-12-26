// Read the ordered arguments of the balance and counter helpers. Preserve
// the enclosing top-level statement for branch and rollback checks.
package main

import (
	"bytes"
	"encoding/json"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"strings"
)

type call struct {
	Name  string
	Args  []string
	Index int
}

type body struct {
	File       int
	Signature  string
	Statements []string
	Calls      []call
}

func text(n ast.Node) string {
	var b bytes.Buffer
	if err := format.Node(&b, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(b.String()), " ")
}

func collect(i int, d *ast.FuncDecl) body {
	b := body{File: i, Signature: text(d.Type)}
	if d.Recv != nil {
		if len(d.Recv.List) != 1 || len(d.Recv.List[0].Names) != 1 {
			panic("receiver")
		}
		r := d.Recv.List[0]
		b.Signature = r.Names[0].Name + " " + text(r.Type) + " " + b.Signature
	}
	for j, stmt := range d.Body.List {
		b.Statements = append(b.Statements, text(stmt))
		ast.Inspect(stmt, func(n ast.Node) bool {
			c, ok := n.(*ast.CallExpr)
			if !ok {
				return true
			}
			name := text(c.Fun)
			switch name[strings.LastIndex(name, ".")+1:] {
			case "AddBalance", "SubBalance", "SetBalance", "addTotal", "subTotal",
				"appendCommit", "OpenEscrowSlot", "DebitEscrowSlot", "preCheck", "buyGas", "refundGas",
				"ApplyCommit", "ApplyDataCommit", "Call":
				r := call{Name: name, Index: j}
				for _, arg := range c.Args {
					r.Args = append(r.Args, text(arg))
				}
				b.Calls = append(b.Calls, r)
			}
			return true
		})
	}
	return b
}

func main() {
	names := strings.Fields("ApplyCommit appendCommit ApplyDataCommit applyCheckedReveal ApplyDataReveal " +
		"OpenEscrowSlot PayEscrowSlot RecommitEscrowSlot CloseEscrowSlot DebitEscrowSlot " +
		"ApplyPolicyReveal SettleAction Transfer buyGas preCheck TransitionDb refundGas Finalize")
	want := map[string]bool{}
	for _, name := range names {
		want[name] = true
	}
	out := map[string]body{}
	for i, path := range os.Args[1:] {
		f, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.SkipObjectResolution)
		if err != nil {
			panic(err)
		}
		for _, decl := range f.Decls {
			d, ok := decl.(*ast.FuncDecl)
			if !ok || !want[d.Name.Name] {
				continue
			}
			if _, seen := out[d.Name.Name]; seen {
				panic("duplicate declaration: " + d.Name.Name)
			}
			out[d.Name.Name] = collect(i, d)
		}
	}
	for k := range want {
		if _, present := out[k]; !present {
			panic("missing declaration: " + k)
		}
	}
	if err := json.NewEncoder(os.Stdout).Encode(out); err != nil {
		panic(err)
	}
}
