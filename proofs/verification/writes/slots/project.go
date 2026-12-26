// Extract the fixed index slot tables and insertion buffer sizes from
// the selected Go syntax. The ledger checker also checks the writer bodies.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/constant"
	"go/format"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"strings"
)

func require(ok bool, reason string) {
	if !ok {
		fmt.Fprintln(os.Stderr, "unsupported slot AST:", reason)
		os.Exit(1)
	}
}

func text(n ast.Node) string {
	var out bytes.Buffer
	if err := format.Node(&out, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(out.String()), " ")
}

type fields map[string]string

func (v fields) number(expr ast.Expr) string {
	raw := strings.ReplaceAll(text(expr), "MarkerSetDepth", v["depth"])
	n, err := types.Eval(token.NewFileSet(), nil, token.NoPos, raw)
	require(err == nil && n.Value != nil && n.Value.Kind() == constant.Int, raw)
	val, ok := constant.Uint64Val(n.Value)
	require(ok && val <= 65536, raw)
	return fmt.Sprint(val)
}

func (v fields) shape(prefix string, a ast.Expr) {
	outer, ok := a.(*ast.ArrayType)
	require(ok && outer.Len != nil, prefix)
	inner, ok := outer.Elt.(*ast.ArrayType)
	require(ok && inner.Len != nil && text(inner.Elt) == "common.Hash", prefix)
	v[prefix+"Rows"] = v.number(outer.Len)
	v[prefix+"Cols"] = v.number(inner.Len)
}

func table(fn *ast.FuncDecl, pattern, fallback string) string {
	b := fn.Body.List
	require(len(b) == 2 && text(b[1]) == fallback, fn.Name.Name)
	for _, pair := range [][2]string{{"<", "<"}, {"<=", "≤"}} {
		if text(b[0]) == strings.ReplaceAll(pattern, "?", pair[0]) {
			return pair[1]
		}
	}
	require(false, text(b[0]))
	return ""
}

func (v fields) path(fn *ast.FuncDecl, pos int) {
	b := fn.Body.List
	require(len(b) > pos+2 && text(b[pos+1]) == "path := short[:0]", fn.Name.Name)
	decl, ok := b[pos].(*ast.DeclStmt)
	require(ok, fn.Name.Name)
	array := decl.Decl.(*ast.GenDecl).Specs[0].(*ast.ValueSpec).Type.(*ast.ArrayType)
	width := v.number(array.Len)
	require(text(decl) == "var short ["+width+"]critStep", text(decl))
	if n, ok := v["scratch"]; ok {
		require(n == width, "inconsistent path buffers")
	}
	v["scratch"] = width
	loop := b[pos+2].(*ast.ForStmt)
	require(text(loop.Cond) == "ref&1 == 1" && len(loop.Body.List) >= 7, "path loop")
	shape := text(loop.Body.List[1])
	require(strings.HasPrefix(shape, "if id == 0 || id >= limit || len(path) == 256 { return "), "path guard")
	appendStep := "path = append(path, critStep{id: id, crit: crit, dir: dir"
	if fn.Name.Name == "lowLeaf" {
		appendStep += ", at: refAt"
	}
	require(text(loop.Body.List[6]) == appendStep+"})", "path append")
}

func (v fields) buffers(fn *ast.FuncDecl) {
	b := fn.Body.List
	require(len(b) == 3 && text(b[1]) == "if _, ok := s.writes[key]; !ok { s.order = append(s.order, key) }" && text(b[2]) == "s.writes[key] = value", "set")
	arm := b[0].(*ast.IfStmt)
	require(text(arm.Cond) == "s.writes == nil" && arm.Init == nil && arm.Else == nil && len(arm.Body.List) == 3, "allocation guard")
	init := arm.Body.List
	require(text(init[1]) == "s.writes = make(map[common.Hash]common.Hash, slots)" && text(init[2]) == "s.order = make([]common.Hash, 0, slots)", "reserve")
	decl := init[0].(*ast.DeclStmt).Decl.(*ast.GenDecl)
	require(decl.Tok == token.CONST && len(decl.Specs) == 1, "slots")
	val := decl.Specs[0].(*ast.ValueSpec)
	require(len(val.Names) == 1 && val.Names[0].Name == "slots" && len(val.Values) == 1, "capacity")
	v["reserve"] = v.number(val.Values[0])
}

// The parent write plan and ordered commit are checked by project-ledger.go.
// Its final callback installs the new critical bit, two children and reference.
func checkLinks(fn map[string]*ast.FuncDecl) {
	for name, expected := range map[string]string{
		"leafRef": "return pos << 1",
		"nodeRef": "return id<<1 | 1",
	} {
		b := fn[name].Body.List
		require(len(b) == 1 && text(b[0]) == expected, name)
	}
	b := fn["lowLeaf"].Body.List
	require(len(b) == 21 && text(b[19]) == "apply = func() { dir := bitAt(key, d) "+
		"s.set(s.indexNodeKey(at, critBit), word(d)) "+
		"s.set(s.indexNodeKey(at, critChild+byte(dir)), word(leafRef(at))) "+
		"s.set(s.indexNodeKey(at, critChild+byte(1-dir)), word(sub)) "+
		"s.set(subAt, word(nodeRef(at))) }" && text(b[20]) == "return low, apply, nil", "index updates")
}

func main() {
	f, err := parser.ParseFile(token.NewFileSet(), os.Args[1], nil, parser.SkipObjectResolution)
	require(err == nil, "indexedset.go")
	v := fields{}
	fn := map[string]*ast.FuncDecl{}
	for _, decl := range f.Decls {
		switch d := decl.(type) {
		case *ast.FuncDecl:
			fn[d.Name.Name] = d
		case *ast.GenDecl:
			for _, spec := range d.Specs {
				switch t := spec.(type) {
				case *ast.ValueSpec:
					if len(t.Names) == 1 && len(t.Values) == 1 {
						switch name := t.Names[0].Name; name {
						case "MarkerSetDepth":
							v["depth"] = v.number(t.Values[0])
						case "keyCount", "keyLeaf", "keyNode", "keyIndexRoot", "keyIndexNode", "leafValue", "leafNextValue", "leafNextIndex", "leafExtra", "critBit", "critChild":
							v[name] = v.number(t.Values[0])
						}
					}
				case *ast.TypeSpec:
					if t.Name.Name != "setSpec" {
						continue
					}
					for _, field := range t.Type.(*ast.StructType).Fields.List {
						if len(field.Names) != 1 {
							continue
						}
						switch field.Names[0].Name {
						case "firstNodes":
							v.shape("node", field.Type)
						case "firstBranches":
							v.shape("branch", field.Type)
						}
					}
				}
			}
		}
	}
	for _, name := range []string{"nodeKey", "indexNodeKey", "newSetSpec", "leafRef", "nodeRef", "bitAt", "lowLeaf", "below", "set"} {
		require(fn[name] != nil && fn[name].Body != nil, name)
	}
	checkLinks(fn)
	if len(os.Args) == 3 && os.Args[2] == "search" {
		projectSearch(fn)
		return
	}
	bit := fn["bitAt"].Body.List
	require(len(bit) == 1 && text(bit[0]) == "return uint64(v[k/8]>>(7-k%8)) & 1", "bitAt")
	v["levelCmp"] = table(fn["nodeKey"], "if i < uint64(len(s.sp.firstNodes[0])) && uint(level) ? MarkerSetDepth { return s.sp.firstNodes[level][i] }", "return s.sp.nodeSlot(level, i)")
	v["branchCmp"] = table(fn["indexNodeKey"], "if id ? uint64(len(s.sp.firstBranches)) && field < byte(len(s.sp.firstBranches[0])) { return s.sp.firstBranches[id][field] }", "return s.sp.branchSlot(id, field)")
	v.path(fn["lowLeaf"], 3)
	v.path(fn["below"], 7)
	v.buffers(fn["set"])
	fill := fn["newSetSpec"].Body.List
	require(len(fill) == 9 && text(fill[0]) == "sp.countSlot = K(sp.slotTag, []byte{keyCount})" &&
		text(fill[1]) == "sp.rootSlot = K(sp.slotTag, []byte{keyIndexRoot})" &&
		text(fill[2]) == "for level := range sp.firstNodes { for i := range sp.firstNodes[level] { sp.firstNodes[level][i] = sp.nodeSlot(level, uint64(i)) } }" &&
		text(fill[3]) == "for id := range sp.firstBranches { for field := range sp.firstBranches[id] { sp.firstBranches[id][field] = sp.branchSlot(uint64(id), byte(field)) } }", "table fill")
	body := layout
	for key, val := range v {
		body = strings.ReplaceAll(body, "@"+key+"@", val)
	}
	require(!strings.Contains(body, "@"), "unbound constant")
	fmt.Print(body)
}

const layout = `-- Generated from the indexed tree slot layout and selection guards.
import Std

namespace Ghost.Writes.IndexSlots

def depth : Nat := @depth@
def nodeRows : Nat := @nodeRows@
def nodeColumns : Nat := @nodeCols@
def branchRows : Nat := @branchRows@
def branchColumns : Nat := @branchCols@
def scratch : Nat := @scratch@
def reserve : Nat := @reserve@

def nodeHit (level i : Nat) := decide (i < nodeColumns ∧ level @levelCmp@ depth)
def branchHit (id field : Nat) := decide (id @branchCmp@ branchRows ∧ field < branchColumns)

inductive Coordinate where
  | count
  | leaf (i field : Nat)
  | node (level i : Nat)
  | indexRoot
  | branch (id field : Nat)
  deriving DecidableEq

def five (i : Nat) : List Nat :=
  [(i >>> 32) % 256, (i >>> 24) % 256, (i >>> 16) % 256, (i >>> 8) % 256, i % 256]

def parts : Coordinate → List Nat
  | .count => [@keyCount@]
  | .leaf i field => [@keyLeaf@] ++ five i ++ [field % 256]
  | .node level i => [@keyNode@, level % 256] ++ five i
  | .indexRoot => [@keyIndexRoot@]
  | .branch id field => [@keyIndexNode@] ++ five id ++ [field % 256]

def valueField : Nat := @leafValue@
def nextField : Nat := @leafNextValue@
def pointerField : Nat := @leafNextIndex@
def extraField : Nat := @leafExtra@
def bitField : Nat := @critBit@
def childField : Nat := @critChild@

end Ghost.Writes.IndexSlots
`
