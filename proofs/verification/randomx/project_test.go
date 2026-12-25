package main

import "testing"

func TestGoOctalLiterals(t *testing.T) {
	if parseUintExpr("010") != 8 || parseUintExpr("1 << 010") != 256 {
		t.Fatal("incorrect octal literal or shift")
	}
}
