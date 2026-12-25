package main

import (
	"go/ast"
	"go/parser"
	"go/token"
	"slices"
	"testing"
)

func source(t *testing.T, src string) *ast.File {
	t.Helper()
	f, err := parser.ParseFile(token.NewFileSet(), "", src, 0)
	if err != nil {
		t.Fatal(err)
	}
	return f
}

func TestLocalConstants(t *testing.T) {
	values := env{}
	loadConsts(values, "other.", nil, source(t, "package other; const N=7"))
	f := source(t, `package example
 const (M=N; A,B=1,2; C,D; E Table=iota; F; G=42; H=other.N)
 var magic=[4]byte{'A','B'}`)
	tables := loadConsts(values, "", f, f, source(t, "package example; const N=9"))
	if !slices.Equal(tables, []string{"E", "F"}) {
		t.Errorf("tables: %v", tables)
	}
	for name, want := range map[string]uint64{"M": 9, "C": 1, "D": 2, "E": 3, "F": 4, "H": 7} {
		if got := mustVal(values, name); got != want {
			t.Errorf("%s = %d, want %d", name, got, want)
		}
	}
	if got := extractByteArrayVar(f, "magic"); !slices.Equal(got, []uint64{65, 66, 0, 0}) {
		t.Errorf("magic: %v", got)
	}
}

func TestOverflow(t *testing.T) {
	for _, raw := range []string{"(1 << 64) >> 1", "0xffffffffffffffff+1", "(1<<63)*2"} {
		expr, err := parser.ParseExpr(raw)
		if err != nil {
			t.Fatal(err)
		}
		if _, ok := (env{}).eval(expr); ok {
			t.Errorf("accepted %s", raw)
		}
	}
}

func TestNestedCalls(t *testing.T) {
	for body, want := range map[string]bool{
		"second(); second()":                      false,
		"first(second())":                         false,
		"obj.second(first())":                     true,
		"second(func() { first() })":              false,
		"second(func() int { return first() }())": true,
		"(func(x int) { first() })(second())":     false,
		"first();second()":                        true,
		"first()":                                 false,
		"":                                        false,
	} {
		f := source(t, "package example; func run(){"+body+"}")
		calls := callOrder(findFunc(f, "", "run"), "first", "second")
		if precedes(calls, "first", "second") != want {
			t.Errorf("%q: %v", body, calls)
		}
	}
}
