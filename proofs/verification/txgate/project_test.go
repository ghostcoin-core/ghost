package main

import (
	"go/ast"
	"go/parser"
	"go/token"
	"testing"
)

func expectPanic(t *testing.T, fn func()) {
	t.Helper()
	defer func() {
		if recover() == nil {
			t.Error("expected rejection")
		}
	}()
	fn()
}

func TestGateDeclarations(t *testing.T) {
	var files []*ast.File
	for _, src := range []string{"package a; const Size=1; const Local=Size", "package b; const Size=2; const Total=a.Local+Size"} {
		f, err := parser.ParseFile(token.NewFileSet(), "", src+"; func F(){}; func (*T) M(){}", 0)
		if err != nil {
			t.Fatal(err)
		}
		files = append(files, f)
	}
	vals, funcs := collectDecls(files)
	pkg, rhs := unique(vals, "Total")
	if got := vals.evalUint(rhs, pkg, map[declKey]bool{}); got != 3 {
		t.Errorf("total = %d", got)
	}
	expectPanic(t, func() { unique(vals, "Size") })
	for _, name := range []string{"F", "*T.M"} {
		if funcs[declKey{"a", name}] == nil || funcs[declKey{"b", name}] == nil {
			t.Fatalf("missing %s", name)
		}
		expectPanic(t, func() { unique(funcs, name) })
	}
}

func TestGateRange(t *testing.T) {
	for _, raw := range []string{"1-2", "0xffffffffffffffff+1", "0x8000000000000000*2"} {
		expr, err := parser.ParseExpr(raw)
		if err != nil {
			t.Fatal(err)
		}
		expectPanic(t, func() { values{}.evalUint(expr, "example", map[declKey]bool{}) })
	}
}
