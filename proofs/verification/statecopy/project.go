// Translate the map component of StateDB.Copy and its byte copying
// helpers. The projection models a Go range by any exhaustive traversal.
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
	"strings"
)

func require(ok bool, reason string) {
	if !ok {
		fmt.Fprintln(os.Stderr, "unsupported state copy AST:", reason)
		os.Exit(1)
	}
}
func text(n ast.Node) string {
	var b bytes.Buffer
	if err := format.Node(&b, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(b.String()), " ")
}
func parse(root, path string) map[string]*ast.FuncDecl {
	f, err := parser.ParseFile(token.NewFileSet(), filepath.Join(root, path), nil, parser.SkipObjectResolution)
	require(err == nil, path)
	found := make(map[string]*ast.FuncDecl)
	for _, d := range f.Decls {
		if fn, ok := d.(*ast.FuncDecl); ok {
			name := fn.Name.Name
			if fn.Recv != nil {
				r := fn.Recv.List[0]
				if (text(r.Type) != "*StateDB" && text(r.Type) != "*stateObject") || len(r.Names) != 1 || r.Names[0].Name != "s" {
					continue
				}
				name = text(r.Type)[1:] + "." + name
			}
			require(found[name] == nil, "duplicate "+name)
			found[name] = fn
		}
	}
	return found
}
func projectBytes(fn *ast.FuncDecl) (string, string) {
	require(fn != nil && text(fn.Type) == "func(b []byte) (copiedBytes []byte)", "byte helper signature")
	b := fn.Body.List
	require(len(b) == 4 && text(b[2]) == "copy(copiedBytes, b)" && text(b[3]) == "return", "copy operation")
	var nilResult string
	switch text(b[0]) {
	case "if b == nil { return nil }":
		nilResult = "none"
	case "if b == nil { return []byte{} }":
		nilResult = "some []"
	default:
		require(false, text(b[0]))
	}
	var size string
	switch text(b[1]) {
	case "copiedBytes = make([]byte, len(b))":
		size = "b.length"
	case "copiedBytes = make([]byte, 0)":
		size = "0"
	default:
		require(false, text(b[1]))
	}
	return nilResult, size
}

// Recognize the fresh maps and the writes performed by both nested loops.
// The inner loop must use the same byte operation as the flat loop.
func checkMaps(fn map[string]*ast.FuncDecl) {
	require(fn["copySet"] != nil && fn["copy2DSet"] != nil, "map helpers")
	flat, nested := fn["copySet"], fn["copy2DSet"]
	require(text(flat.Type) == "func[k comparable](set map[k][]byte) map[k][]byte", text(flat.Type))
	require(text(nested.Type) == "func[k comparable](set map[k]map[common.Hash][]byte) map[k]map[common.Hash][]byte", text(nested.Type))
	for _, op := range []struct {
		fn          *ast.FuncDecl
		alloc, fill string
	}{
		{flat, "copied := make(map[k][]byte, len(set))", "for key, val := range set { copied[key] = common.CopyBytes(val) }"},
		{nested, "copied := make(map[k]map[common.Hash][]byte, len(set))", "for addr, subset := range set { copied[addr] = make(map[common.Hash][]byte, len(subset)) for key, val := range subset { copied[addr][key] = common.CopyBytes(val) } }"},
	} {
		b := op.fn.Body.List
		require(len(b) == 3 && text(b[0]) == op.alloc && text(b[1]) == op.fill && text(b[2]) == "return copied", op.fn.Name.Name)
	}
}

type transfer struct {
	field, helper, kind, empty string
}

var transfers = []transfer{
	{"accounts", "copySet", "copyFlat", "make(map[common.Hash][]byte)"},
	{"storages", "copy2DSet", "copyNested", "make(map[common.Hash]map[common.Hash][]byte)"},
	{"accountsOrigin", "copySet", "copyFlat", "make(map[common.Address][]byte)"},
	{"storagesOrigin", "copy2DSet", "copyNested", "make(map[common.Address]map[common.Hash][]byte)"},
}

func projectFields(fn *ast.FuncDecl) string {
	require(fn != nil && text(fn.Type) == "func() *StateDB", "copy signature")
	body := fn.Body.List
	require(len(body) >= 2 && text(body[len(body)-1]) == "return state", "copy return")
	first, ok := body[0].(*ast.AssignStmt)
	require(ok && first.Tok == token.DEFINE && len(first.Lhs) == 1 && text(first.Lhs[0]) == "state" && len(first.Rhs) == 1, "state binding")
	ptr, ok := first.Rhs[0].(*ast.UnaryExpr)
	require(ok && ptr.Op == token.AND, "state address")
	lit, ok := ptr.X.(*ast.CompositeLit)
	require(ok && text(lit.Type) == "StateDB", "state literal")
	values := map[string]string{}
	for _, pair := range lit.Elts {
		kv, ok := pair.(*ast.KeyValueExpr)
		require(ok, "unnamed field")
		key := text(kv.Key)
		require(values[key] == "", "duplicate "+key)
		values[key] = text(kv.Value)
	}
	for _, stmt := range body[1:] {
		ast.Inspect(stmt, func(node ast.Node) bool {
			if sel, ok := node.(*ast.SelectorExpr); ok {
				for _, t := range transfers {
					require(sel.Sel.Name != t.field, "later access "+t.field)
				}
			}
			return true
		})
	}
	var b strings.Builder
	for _, t := range transfers {
		var result string
		switch values[t.field] {
		case t.helper + "(s." + t.field + ")":
			result = t.kind + " s." + t.field + " o." + t.field
		case t.empty:
			result = "emptyRows"
		default:
			require(false, t.field+" source "+values[t.field])
		}
		fmt.Fprintf(&b, "  %s := %s\n", t.field, result)
	}
	return b.String()
}

// Check which values enter the history set on ordinary updates.
// Destruction, encoding and backend persistence are separate obligations.
func firstWrite(fn *ast.FuncDecl, index, body string) string {
	require(fn != nil, "first write")
	result := ""
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		cond, ok := n.(*ast.IfStmt)
		if !ok || cond.Init == nil || text(cond.Init) != "_, ok := "+index {
			return true
		}
		require(result == "" && cond.Else == nil && text(cond.Body) == body, "first write "+text(cond.Body))
		switch text(cond.Cond) {
		case "!ok":
			result = "!old.isSome"
		case "ok":
			result = "old.isSome"
		default:
			require(false, text(cond.Cond))
		}
		return true
	})
	require(result != "", index)
	return result
}

func history(state, object map[string]*ast.FuncDecl) (string, string) {
	acc, slot := state["StateDB.updateStateObject"], object["stateObject.updateTrie"]
	require(acc != nil && slot != nil && state["StateDB.Commit"] != nil, "history methods")
	require(strings.Contains(text(acc.Body), "s.accounts[obj.addrHash] = types.SlimAccountRLP(obj.data) if _, ok :="), "current account")
	for _, part := range []string{
		"for key, value := range s.pendingStorage { if value == s.originStorage[key] { continue } prev := s.originStorage[key] s.originStorage[key] = value",
		"khash := crypto.HashData(s.db.hasher, key[:]) storage[khash] = encoded",
		"if origin == nil { if origin = s.db.storagesOrigin[s.address]; origin == nil { origin = make(map[common.Hash][]byte) s.db.storagesOrigin[s.address] = origin } } if _, ok :=",
	} {
		require(strings.Contains(text(slot.Body), part), part)
	}
	require(strings.Contains(text(state["StateDB.Commit"].Body),
		"set := triestate.New(s.accountsOrigin, s.storagesOrigin, incomplete) if err := s.db.TrieDB().Update(root, origin, block, nodes, set); err != nil"), "history update")
	return firstWrite(acc, "s.accountsOrigin[obj.address]",
			"{ if obj.origin == nil { s.accountsOrigin[obj.address] = nil } else { s.accountsOrigin[obj.address] = types.SlimAccountRLP(*obj.origin) } }"),
		firstWrite(slot, "origin[khash]",
			"{ if prev == (common.Hash{}) { origin[khash] = nil } else { b, _ := rlp.EncodeToBytes(common.TrimLeftZeroes(prev[:])) origin[khash] = b } }")
}

func main() {
	require(len(os.Args) == 2, "node path")
	state := parse(os.Args[1], "core/state/statedb.go")
	raw := parse(os.Args[1], "common/bytes.go")
	nilResult, size := projectBytes(raw["CopyBytes"])
	checkMaps(state)
	fields := projectFields(state["StateDB.Copy"])
	acc, slot := history(state, parse(os.Args[1], "core/state/state_object.go"))
	fmt.Printf(layout, nilResult, size, fields, acc, slot)
}

const layout = `-- Generated by project.go from Go byte buffers and map initializers.
import CopyTypes

namespace Ghost.StateCopy

def copyBytes : Stored → Stored
  | none => %s
  | some b => some (copyInto (List.replicate %s 0) b)

def copyFlat (s : Flat) (order : List Nat) : Flat :=
  fill (fun k => (s k).map copyBytes) order emptyRows

def copyNested (s : Nested) (o : Traversal) : Nested :=
  fill (fun a => (s a).map fun row => copyFlat row (o.slots a)) o.owners emptyRows

def copyFields (s : Fields) (o : Orders) : Fields where
%s
def accountFirst (old : Option Stored) (base : Stored) : Option Stored :=
  if %s then some base else old

def slotFirst (old : Option Stored) (prev : Stored) : Option Stored :=
  if %s then some prev else old

end Ghost.StateCopy
`
