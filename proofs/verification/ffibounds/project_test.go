package main

import "testing"

func TestBudgetLiteral(t *testing.T) {
	const prefix = "const B: DeserializeBudget = DeserializeBudget {max_seqs:1,max_seq_len:2,max_elems:3,max_depth: "
	_, _, _, depth := parseRustBudget(prefix+"2_4,};", "B")
	if depth != 24 {
		t.Fatalf("depth = %d", depth)
	}
	defer func() {
		if recover() == nil {
			t.Fatal("accepted partial expression")
		}
	}()
	parseRustBudget(prefix+"12 * 2,};", "B")
}
