package main

import (
	"go/ast"
	"go/parser"
	"go/token"
	"testing"
)

func TestPoolConstants(t *testing.T) {
	var files []*ast.File
	for _, src := range []string{"package a; const Limit=1", `package b
 const Limit=2
 const Total=a.Limit+Limit
 const Sum=(18446744073709551615+1)/2
 const Product=0x8000000000000000*2
 var DefaultConfig=Config{Size:Limit,Extra:a.Limit}`} {
		f, err := parser.ParseFile(token.NewFileSet(), "", src, 0)
		if err != nil {
			t.Fatal(err)
		}
		files = append(files, f)
	}
	env := map[string]uint64{}
	collectConsts(files, env)
	if len(env) != 3 || env["b.Total"] != 3 || env["a.Limit"] != 1 || env["b.Limit"] != 2 {
		t.Fatalf("constants: %v", env)
	}
	cfg := extractDefaultConfig(files[1], env)
	if cfg["Size"] != 2 || cfg["Extra"] != 1 {
		t.Fatalf("config: %v", cfg)
	}
}
