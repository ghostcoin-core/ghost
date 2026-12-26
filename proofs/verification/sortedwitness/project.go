// Check the ordered walk, sparse builder, dense builder, and common
// output loop. Extract the arithmetic and guard choices into Lean.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"strconv"
	"strings"
)

func check(ok bool, msg string) {
	if !ok {
		fmt.Fprintln(os.Stderr, "unsupported witness AST:", msg)
		os.Exit(1)
	}
}

func text(n ast.Node) string {
	var b bytes.Buffer
	check(format.Node(&b, token.NewFileSet(), n) == nil, "format")
	return strings.Join(strings.Fields(b.String()), " ")
}

type program struct {
	fn    map[string][]ast.Stmt
	terms map[string]string
}

func parse(files ...string) program {
	p := program{map[string][]ast.Stmt{}, map[string]string{}}
	for _, name := range files {
		f, err := parser.ParseFile(token.NewFileSet(), name, nil, parser.SkipObjectResolution)
		check(err == nil, "parse")
		for _, decl := range f.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				if d.Body != nil {
					check(p.fn[d.Name.Name] == nil, "ambiguous method "+d.Name.Name)
					p.fn[d.Name.Name] = d.Body.List
				}
			case *ast.GenDecl:
				if d.Tok != token.CONST {
					continue
				}
				for _, s := range d.Specs {
					val := s.(*ast.ValueSpec)
					if len(val.Names) == 1 && val.Names[0].Name == "MarkerSetDepth" {
						check(len(val.Values) == 1, "depth")
						n, err := strconv.Atoi(text(val.Values[0]))
						check(err == nil && n > 0 && n < 64, "depth")
						p.terms["height"] = strconv.Itoa(n)
					}
				}
			}
		}
	}
	return p
}

func (p program) statements(name string, n int) []ast.Stmt {
	b := p.fn[name]
	check(len(b) == n, name)
	return b
}

func exact(s ast.Stmt, want string) {
	check(text(s) == want, text(s))
}

// Normalize a translated operator to its reviewed spelling before
// checking the rest of the statement, including argument order.
func (p program) take(body *string, name, normal, other, lean, alt string) {
	switch {
	case strings.Count(*body, normal) == 1:
		p.terms[name] = lean
	case strings.Count(*body, other) == 1:
		p.terms[name] = alt
		*body = strings.Replace(*body, other, normal, 1)
	default:
		check(false, name)
	}
}

func (p program) walk() {
	b := p.statements("SortedWitnessesLimited", 17)
	for i, want := range []string{
		"if err := Release.Check(); err != nil { return nil, nil, common.Hash{}, err }",
		"sp, err := set.spec()",
		"if err != nil { return nil, nil, common.Hash{}, err }",
		"s := newISet(sp, st)",
		"var count uint64",
		"if sp.sequential { if count, err = s.count(); err != nil { return nil, nil, common.Hash{}, err } }",
		"var ( positions []uint64 leaves []setLeaf seen = make(map[uint64]struct{}) )",
		"pos := uint64(0)",
	} {
		exact(b[i], want)
	}
	loop, ok := b[8].(*ast.ForStmt)
	check(ok && loop.Init == nil && loop.Cond == nil && loop.Post == nil && len(loop.Body.List) == 13, "walk")
	for i, want := range []string{
		`if uint64(len(leaves)) >= sortedLimit { return nil, nil, common.Hash{}, s.corrupt("more than %d linked leaves", sortedLimit) }`,
		`if uint64(len(leaves)) >= limit { return nil, nil, common.Hash{}, fmt.Errorf("restore index exceeds the limit of %d leaves", limit) }`,
		`if _, dup := seen[pos]; dup { return nil, nil, common.Hash{}, s.corrupt("leaf %d linked twice", pos) }`,
		"seen[pos] = struct{}{}",
		"l, err := s.leaf(pos)",
		"if err != nil { return nil, nil, common.Hash{}, err }",
		`if pos != 0 && l.key == (common.Hash{}) { return nil, nil, common.Hash{}, s.corrupt("link to unused leaf %d", pos) }`,
		`if n := len(leaves); n > 0 && bytes.Compare(leaves[n-1].key[:], l.key[:]) >= 0 { return nil, nil, common.Hash{}, s.corrupt("leaf %d out of key order", pos) }`,
		"positions = append(positions, pos)",
		"leaves = append(leaves, l)",
		`if l.nextKey == (common.Hash{}) { if l.nextIndex != 0 { return nil, nil, common.Hash{}, s.corrupt("last leaf %d links to %d", pos, l.nextIndex) } break }`,
		`if sp.sequential && l.nextIndex >= count { return nil, nil, common.Hash{}, s.corrupt("leaf %d links past the count %d", pos, count) }`,
		"pos = l.nextIndex",
	} {
		exact(loop.Body.List[i], want)
	}
	exact(b[9], `if sp.sequential && uint64(len(leaves)) != count { return nil, nil, common.Hash{}, s.corrupt("%d linked leaves, count %d", len(leaves), count) }`)
	exact(b[10], "if densePositions(positions) { return s.denseWitnesses(positions, leaves) }")
	exact(p.statements("index5", 1)[0], "return []byte{byte(v >> 32), byte(v >> 24), byte(v >> 16), byte(v >> 8), byte(v)}")
}

const fill = "for i, l := range leaves { levels[0][positions[i]] = sp.hashLeaf(l) }"
const finish = "return s.sortedRecords(positions, leaves, nodeAt)"

func (p program) sparse() {
	b := p.statements("SortedWitnessesLimited", 17)
	exact(b[11], "levels := make([]map[uint64]common.Hash, MarkerSetDepth+1)")
	exact(b[12], "levels[0] = make(map[uint64]common.Hash, len(leaves))")
	exact(b[13], fill)
	exact(b[14], "nodeAt := func(level int, i uint64) common.Hash { if h, ok := levels[level][i]; ok { return h } return sp.defaultNode(level, i) }")
	body := text(b[15])
	p.take(&body, "parent", "i >> 1", "i >> 2", "1", "2")
	p.take(&body, "first", "p<<1)", "p<<2)", "1", "2")
	p.take(&body, "second", "p<<1|1", "p<<1|2", "1", "2")
	check(body == "for level := 0; level < MarkerSetDepth; level++ { up := make(map[uint64]common.Hash, len(levels[level])/2+1) "+
		"for i := range levels[level] { p := i >> 1 if _, done := up[p]; done { continue } "+
		"up[p] = sp.hashNode(level, nodeAt(level, p<<1), nodeAt(level, p<<1|1)) } levels[level+1] = up }", "sparse parents")
	exact(b[16], finish)
}

func (p program) dense() {
	checkDense := p.statements("densePositions", 2)
	guard := text(checkDense[0])
	p.take(&guard, "outside", "pos >= uint64", "pos > uint64", "≥", ">")
	check(guard == "for _, pos := range positions { if pos >= uint64(len(positions)) { return false } }", "dense guard")
	exact(checkDense[1], "return true")
	b := p.statements("denseWitnesses", 7)
	exact(b[0], "sp := s.sp")
	exact(b[1], "var levels [MarkerSetDepth + 1][]common.Hash")
	exact(b[2], "levels[0] = make([]common.Hash, len(leaves))")
	exact(b[3], fill)
	reader := text(b[4])
	p.take(&reader, "row", "i < uint64", "i <= uint64", "<", "≤")
	check(reader == "nodeAt := func(level int, i uint64) common.Hash { if i < uint64(len(levels[level])) { return levels[level][i] } return sp.defaultNode(level, i) }", "row reader")
	body := text(b[5])
	p.take(&body, "width", "(len(row)+1)/2", "len(row)/2", "(n+1)/2", "n/2")
	p.take(&body, "left", "row[2*i]", "row[2*i+1]", "2*i", "2*i+1")
	p.take(&body, "right", "uint64(2*i+1)", "uint64(2*i)", "2*i+1", "2*i")
	check(body == "for level := 0; level < MarkerSetDepth; level++ { row := levels[level] up := make([]common.Hash, (len(row)+1)/2) "+
		"for i := range up { up[i] = sp.hashNode(level, row[2*i], nodeAt(level, uint64(2*i+1))) } levels[level+1] = up }", "dense parents")
	exact(b[6], finish)
}

func (p program) records() {
	b := p.statements("sortedRecords", 7)
	exact(b[0], "sp := s.sp")
	exact(b[1], "root = nodeAt(MarkerSetDepth, 0)")
	guard := text(b[2])
	p.take(&guard, "match", "stored != root", "stored == root", "=", "≠")
	check(guard == `if stored := s.root(); stored != root { return nil, nil, common.Hash{}, s.corrupt("leaves fold to %x, stored root %x", root, stored) }`, "root guard")
	exact(b[3], "witnesses = make([][]byte, len(leaves))")
	exact(b[4], "keys = make([]common.Hash, len(leaves))")
	body := text(b[5])
	p.take(&body, "sibling", "p^1", "p^2", "1", "2")
	p.take(&body, "step", "p >>= 1", "p >>= 2", "1", "2")
	const payload = "w = append(w, sp.fields(l)...) "
	const index = "w = append(w, index5(positions[i])...) "
	p.take(&body, "bytes", payload+index, index+payload, "payload ++ index", "index ++ payload")
	check(body == "for i, l := range leaves { w := make([]byte, 0, sp.witnessSize()) "+payload+index+
		"p := positions[i] for level := 0; level < MarkerSetDepth; level++ { h := nodeAt(level, p^1) w = append(w, h[:]...) p >>= 1 } witnesses[i], keys[i] = w, l.key }", "records")
	exact(b[6], "return witnesses, keys, root, nil")
}

func main() {
	p := parse(os.Args[1:]...)
	p.walk()
	p.sparse()
	p.dense()
	p.records()
	source := layout
	for name, val := range p.terms {
		source = strings.ReplaceAll(source, "@"+name+"@", val)
	}
	check(!strings.Contains(source, "@"), "missing term")
	fmt.Print(source)
}

const layout = `-- Generated from SortedWitnessesLimited and its node readers.
import Std

namespace Ghost.SortedWitness

def height : Nat := @height@
def outside (p n : Nat) := decide (p @outside@ n)
def inRow (p n : Nat) := decide (p @row@ n)
def nextWidth (n : Nat) := @width@
def left (i : Nat) := @left@
def right (i : Nat) := @right@
def parentOf (i : Nat) := i >>> @parent@
def first (i : Nat) := i <<< @first@
def second (i : Nat) := (i <<< 1) ||| @second@
def sibling (p : Nat) := p ^^^ @sibling@
def step (p : Nat) := p >>> @step@
def matching (stored built : Nat) := decide (stored @match@ built)
def witnessBytes (payload index path : List Nat) := @bytes@ ++ path

end Ghost.SortedWitness
`
