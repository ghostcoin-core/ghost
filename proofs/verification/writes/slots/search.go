package main

import (
	"fmt"
	"go/ast"
	"strings"
)

// Read the exact sequence of Go statements, including the intervening
// error returns. Only explicitly translated operator variants are accepted.
type cursor struct {
	name string
	rest []ast.Stmt
}

func (c *cursor) next() ast.Stmt {
	require(len(c.rest) > 0, c.name)
	s := c.rest[0]
	c.rest = c.rest[1:]
	return s
}

func (c *cursor) expect(stmts ...string) {
	for _, want := range stmts {
		got := text(c.next())
		require(got == want, c.name+" wanted "+want+" got "+got)
	}
}

func (c *cursor) choose(pattern, first, other, normal, alternate string) string {
	stmt := text(c.next())
	if stmt == strings.Replace(pattern, "@", first, 1) {
		return normal
	}
	require(stmt == strings.Replace(pattern, "@", other, 1), c.name+" unexpected "+stmt)
	return alternate
}

func (c *cursor) loop(head string) *cursor {
	s, ok := c.next().(*ast.ForStmt)
	require(ok && strings.HasPrefix(text(s), head+" { "), c.name+" loop")
	return &cursor{c.name + " loop", s.Body.List}
}

func (c *cursor) end() {
	require(len(c.rest) == 0, c.name+" extra statements")
}

func (c *cursor) walk(primary bool) {
	fail := "return 0, err"
	nodeError := "return 0, "
	if primary {
		fail = "return 0, nil, err"
		nodeError = "return 0, nil, "
	}
	c.expect("refAt := s.indexRootKey()",
		`ref, err := s.uint(refAt, "index root")`, "if err != nil { "+fail+" }",
		"var short [16]critStep", "path := short[:0]")
	loop := c.loop("for ref&1 == 1")
	loop.expect("id := ref >> 1",
		"if id == 0 || id >= limit || len(path) == 256 { "+nodeError+`s.corrupt("index node %d", id) }`,
		`crit, err := s.uint(s.indexNodeKey(id, critBit), "index bit")`, "if err != nil { "+fail+" }")
	if primary {
		loop.expect(`if crit > 255 || (len(path) > 0 && crit <= path[len(path)-1].crit) { return 0, nil, s.corrupt("index bit %d", crit) }`,
			"dir := bitAt(key, crit)", "path = append(path, critStep{id: id, crit: crit, dir: dir, at: refAt})",
			"refAt = s.indexNodeKey(id, critChild+byte(dir))",
			`if ref, err = s.uint(refAt, "index child"); err != nil { return 0, nil, err }`)
	} else {
		loop.expect(`if crit > 255 { return 0, s.corrupt("index bit %d", crit) }`,
			"dir := bitAt(key, crit)", "path = append(path, critStep{id: id, crit: crit, dir: dir})",
			`if ref, err = s.uint(s.indexNodeKey(id, critChild+byte(dir)), "index child"); err != nil { return 0, err }`)
	}
	loop.end()
}

func projectSearch(fn map[string]*ast.FuncDecl) {
	body := func(name string) *cursor {
		require(fn[name] != nil && fn[name].Body != nil, name)
		return &cursor{name, fn[name].Body.List}
	}
	guard := body("uint")
	guard.expect("v, ok := readUint(s.get(key))", `if !ok { return 0, s.corrupt("%s out of range", what) }`, "return v, nil")
	guard.end()
	limit := body("limit")
	limit.expect("if s.sp.sequential { return s.count() }", "return markerSetCapacity, nil")
	limit.end()
	count := body("count")
	count.expect(`n, err := s.uint(s.countKey(), "leaf count")`, "if err != nil { return 0, err }",
		"if n == 0 { return 1, nil }",
		`if n == 1 || n > markerSetCapacity { return 0, s.corrupt("leaf count %d", n) }`, "return n, nil")
	count.end()
	bit := body("bitAt")
	bitPos := bit.choose("return uint64(v[k/8]>>(@)) & 1", "7-k%8", "k%8", "7 - i % 8", "i % 8")
	bit.end()

	low := body("lowLeaf")
	low.walk(true)
	low.expect("best := ref >> 1", `if best >= limit { return 0, nil, s.corrupt("index leaf %d", best) }`,
		"value := s.get(s.leafKey(best, leafValue))")
	spent := low.choose("if value @ key { return 0, nil, ErrMarkerSpent }", "==", "!=", "==", "!=")
	low.expect("var d uint64")
	scan := low.choose("for bitAt(value, d) @ bitAt(key, d) { d++ }", "==", "!=", "==", "!=")
	low.expect("k := 0")
	advance := low.choose("for k < len(path) && path[k].crit @ d { k++ }", "<", "<=", "<", "≤")
	low.expect("subAt := refAt", "if k < len(path) { subAt = path[k].at }",
		`sub, err := s.uint(subAt, "index reference")`, "if err != nil { return 0, nil, err }")
	useMax := low.choose("if bitAt(key, d) == @ { if low, err = s.maxLeaf(sub, limit); err != nil { return 0, nil, err } } "+
		"else { if low, err = s.leftOfLastRight(path[:k], limit, key); err != nil { return 0, nil, err } }", "1", "0", "dir", "!dir")
	// checkLinks already verified this callback and its references.
	require(len(low.rest) == 2, "lowLeaf tail")
	low.next()
	low.expect("return low, apply, nil")
	low.end()

	prior := body("leftOfLastRight")
	prior.expect("j := len(path) - 1")
	skip := prior.choose("for j >= 0 && path[j].dir == @ { j-- }", "0", "1", "!dir", "dir")
	prior.expect(`if j < 0 { return 0, s.corrupt("has no key below %x", key) }`)
	previous := prior.choose(`left, err := s.uint(s.indexNodeKey(path[j].id, @), "index child")`,
		"critChild", "critChild+1", "(left _right : α) : α := left", "(_left right : α) : α := right")
	prior.expect("if err != nil { return 0, err }", "return s.maxLeaf(left, limit)")
	prior.end()

	below := body("below")
	below.expect("limit, err := s.limit()", "if err != nil { return 0, err }", "low, _, err := s.lowLeaf(key, limit, 0)")
	repeat := below.choose("if err @ ErrMarkerSpent { return low, err }", "!=", "==", "duplicate", "!duplicate")
	below.walk(false)
	below.expect("return s.leftOfLastRight(path, limit, key)")
	below.end()

	max := body("maxLeaf")
	loop := max.loop("for steps := 0; ref&1 == 1; steps++")
	loop.expect("id := ref >> 1",
		`if id == 0 || id >= limit || steps == 256 { return 0, s.corrupt("index node %d", id) }`,
		"var err error")
	last := loop.choose(`if ref, err = s.uint(s.indexNodeKey(id, @), "index child"); err != nil { return 0, err }`,
		"critChild+1", "critChild", "(_left right : α) : α := right", "(left _right : α) : α := left")
	loop.end()
	max.expect(`if ref>>1 >= limit { return 0, s.corrupt("index leaf %d", ref>>1) }`, "return ref >> 1, nil")
	max.end()
	fmt.Printf(searchLayout, bitPos, scan, advance, useMax, skip, spent, repeat, last, previous)
}

const searchLayout = `-- Generated from the ordered search and predecessor helpers.
import SlotLayout

namespace Ghost.Writes.Search
open Ghost.Writes.IndexSlots

def width : Nat := 256

def turn (key i : Nat) : Bool :=
  ((key >>> (8 * (31 - i / 8))) %% 256).testBit (%s)

def scanning (a b : Bool) : Bool := a %s b
def advance (i d : Nat) : Bool := decide (i %s d)
def fromSubtree (dir : Bool) : Bool := %s
def skip (dir : Bool) : Bool := %s
def spent (found key : Nat) : Bool := found %s key
def repeatWalk (duplicate : Bool) : Bool := %s
def start : Coordinate := .indexRoot
def child (id : Nat) (dir : Bool) : Coordinate := .branch id (childField + dir.toNat)
def rightmost %s
def earlier %s

end Ghost.Writes.Search
`
