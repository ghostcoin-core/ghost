package main

import (
	"go/ast"
	"go/parser"
	"go/token"
	"strings"
	"testing"
)

func TestParseGoInt(t *testing.T) {
	for lit, want := range map[string]string{"010": "8", "0b101": "5", "0o10": "8", "0x_FF": "255", "20_000": "20000"} {
		if got := parseGoInt(lit); got != want {
			t.Errorf("parseGoInt(%q) = %s, want %s", lit, got, want)
		}
	}
}

func parseTestFunc(t *testing.T, body string) *ast.FuncDecl {
	t.Helper()
	file, err := parser.ParseFile(token.NewFileSet(), "example.go", "package example; func example() {"+body+"}", parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	return findFunc(file, "", "example")
}

func expectRejection(t *testing.T, translate func()) {
	t.Helper()
	defer func() {
		if recover() == nil {
			t.Error("unsupported source was accepted")
		}
	}()
	translate()
}

func TestReadAmountReturns(t *testing.T) {
	const body = `
 if len(w) != 32 { return nil, fmt.Errorf("%w: %d bytes", ErrAmountRange, len(w)) }
 for _, b := range w[:20] { if b != 0 { return nil, ErrAmountRange } }
 return new(uint256.Int).SetBytes(w), nil
 `
	translateReadAmount(parseTestFunc(t, body))
	for old, replacement := range map[string]string{
		`nil, fmt.Errorf("%w: %d bytes", ErrAmountRange, len(w))`: "nil, nil",
		"nil, ErrAmountRange": "nil, nil",
		"SetBytes(w), nil":    "SetBytes(w), ErrAmountRange",
	} {
		fn := parseTestFunc(t, strings.Replace(body, old, replacement, 1))
		expectRejection(t, func() { translateReadAmount(fn) })
	}
}

func TestOverflowOperation(t *testing.T) {
	for _, call := range []string{"AddOverflow(a, b)", "MulOverflow(a, b, c)"} {
		stmt := parseTestFunc(t, "burn, overflow := x."+call).Body.List[0]
		expectRejection(t, func() { overflowArgs(stmt, "x.MulOverflow", "burn", "overflow", exprCtx{}) })
	}
}

func TestFeeStepReceiver(t *testing.T) {
	const body = "next, o1 := new(uint256.Int).AddOverflow(u, new(uint256.Int).Div(u, eight))"
	check := func(src string) {
		stmt := parseTestFunc(t, src).Body.List[0]
		overflowArgs(stmt, "new(uint256.Int).AddOverflow", "next", "o1", exprCtx{})
	}
	check(body)
	expectRejection(t, func() { check(strings.Replace(body, "new(uint256.Int)", "u", 1)) })
}
