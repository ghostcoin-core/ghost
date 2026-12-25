package main

import (
	"go/parser"
	"go/token"
	"testing"
)

func TestCheckpointSource(t *testing.T) {
	f, err := parser.ParseFile(token.NewFileSet(), "", `//go:build !release

package example
//go:build release
type config struct {A,B bool; Embedded}
`, parser.ParseComments)
	if err != nil {
		t.Fatal(err)
	}
	if !hasBuildTag(f, "!release") || hasBuildTag(f, "release") {
		t.Fatal("only the leading tag should select this file")
	}
	if n := structFieldCount(f, "config"); n != 3 {
		t.Fatalf("got %d fields, want 3", n)
	}
}
