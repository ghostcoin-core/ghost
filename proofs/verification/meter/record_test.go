// Runs as a test overlay in the pinned node.
package vm

import (
	"fmt"
	"math/big"
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/params/vars"
	"github.com/holiman/uint256"
)

type guardGasStep struct {
	pc, op, gas, cost, requested, sent, spent uint64
}

type guardGasLog struct {
	nativeTracer
	steps []guardGasStep
}

func (m *guardGasLog) CaptureState(pc uint64, op OpCode, gas, cost uint64, scope *ScopeContext, _ []byte, _ int, err error) {
	if err != nil {
		panic(err)
	}
	r := guardGasStep{pc: pc, op: uint64(op), gas: gas, cost: cost}
	if op == CALL || op == STATICCALL {
		r.requested = scope.Stack.Back(0).Uint64()
	}
	m.steps = append(m.steps, r)
}

func (m *guardGasLog) complete(t *testing.T, left uint64) {
	t.Helper()
	native := m.native
	for i := range m.steps {
		r := &m.steps[i]
		if r.requested != 0 {
			if len(native) == 0 || native[0].err != nil || uint64(native[0].op) != r.op {
				t.Fatalf("wrong call at %d", r.pc)
			}
			r.sent, r.spent = native[0].gas, native[0].used
			native = native[1:]
			if r.cost < r.sent || r.sent < r.spent {
				t.Fatal("call gas")
			}
			got, err := callGas(true, r.gas, r.cost-r.sent, uint256.NewInt(r.requested))
			if err != nil || got != r.sent {
				t.Fatalf("call forwarding at %d: %+v have %d", r.pc, *r, got)
			}
		}
		next := left
		if i+1 < len(m.steps) {
			next = m.steps[i+1].gas
		}
		if r.cost > r.gas || r.gas-r.cost+(r.sent-r.spent) != next {
			t.Fatalf("accounting at %d", r.pc)
		}
	}
	if len(native) != 0 || len(m.steps) == 0 || m.steps[len(m.steps)-1].op != uint64(STOP) {
		t.Fatal("incomplete trace")
	}
}

func guardPath(t *testing.T, payment bool, debit, budget uint64) []guardGasStep {
	t.Helper()
	g := newGuardCancelSetup(t)
	r := new(guardGasLog)
	var left uint64
	var err error
	if payment {
		if debit != 0 {
			g.settle(g.marker, debit)
		}
		machine := g.at(guardFloorHeight, guardFloorTime, nil, r)
		_, left, err = machine.Call(AccountRef(policySender2), g.guard, guardReleaseIn(g.marker), budget, new(uint256.Int))
	} else {
		action := g.settle(g.marker, debit)
		g.tx = &TxContext{Origin: ghost.ActionCallerAddress, GasPrice: new(big.Int)}
		machine := g.at(guardOpenHeight+1, guardOpenTime+30, action, r)
		_, left, err = machine.Call(AccountRef(ghost.ActionCallerAddress), g.guard, g.input(1000-debit), budget, new(uint256.Int))
	}
	if err != nil {
		t.Fatal(err)
	}
	slot := g.escrowSlot(g.marker)
	if slot.Open || !slot.Balanced() {
		t.Fatal("failed to close")
	}
	if payment {
		if slot.Paid.Uint64() != 1000-debit || g.balance(g.dest) != 1000-debit {
			t.Fatal("incorrect release")
		}
	} else if slot.Recommitted.Uint64() != 1000-debit || coinLeaves(g.policyEnv) != 1 {
		t.Fatal("incorrect cancellation")
	}
	r.complete(t, left)
	return r.steps
}

func writeSteps(text *strings.Builder, name string, base []guardGasStep) {
	fmt.Fprintf(text, "\ndef %s : List Step := [\n", name)
	for i, r := range base {
		if i != 0 {
			text.WriteString(",\n")
		}
		fmt.Fprintf(text, "  ⟨%d, %d, %d, %d, %d, %d, %d⟩", r.pc, r.op, r.gas, r.cost, r.requested, r.sent, r.spent)
	}
	text.WriteString("]\n")
}

func TestGuardMeterRows(t *testing.T) {
	var text strings.Builder
	text.WriteString("-- Generated with the selected node's Guard and native calls.\nnamespace Ghost.Meter\n\n")
	for _, p := range []struct {
		name  string
		value uint64
	}{
		{"allowance", ghostpriv.ActionCallGas}, {"recommit", EscrowRecommitGas}, {"pay", EscrowPayGas}, {"marker", EscrowActionMarkerGas},
		{"settle", EscrowActionSettleGas}, {"lookup", EscrowSlotGas}, {"appendCost", ghost.CommitExecutionGas},
		{"logBase", vars.LogGas}, {"topicCost", vars.LogTopicGas}, {"logByte", vars.LogDataGas},
		{"payload", closingBytes}, {"estimate", closingBudget}, {"baseAction", ghostpriv.GasAction},
	} {
		fmt.Fprintf(&text, "def %s : Nat := %d\n", p.name, p.value)
	}
	text.WriteString("\nstructure Step where\n  pc : Nat\n  op : Nat\n  gas : Nat\n  cost : Nat\n  requested : Nat\n  sent : Nat\n  spent : Nat\n")
	for i, name := range []string{"cancel", "release"} {
		pay := i == 1
		base := guardPath(t, pay, 150, ghostpriv.ActionCallGas)
		for _, debit := range []uint64{1, 2, 149, 151, 499, 500, 999} {
			if !slices.Equal(base, guardPath(t, pay, debit, ghostpriv.ActionCallGas)) {
				t.Fatalf("changed %s costs", name)
			}
		}
		if pay && !slices.Equal(base, guardPath(t, true, 0, ghostpriv.ActionCallGas)) {
			t.Fatal("full release")
		}
		writeSteps(&text, name, base)
	}
	text.WriteString("\nend Ghost.Meter\n")
	if err := os.WriteFile(os.Getenv("GHOST_GUARD_METER"), []byte(text.String()), 0600); err != nil {
		t.Fatal(err)
	}
}

func TestGuardMeterBound(t *testing.T) {
	var left uint64
	switch EscrowRecommitGas {
	case 31_000:
		left = 215322
		guardPath(t, false, 150, 35154)
		guardPath(t, true, 150, 76869)
	case 238_256:
		left = 8066
	case 240_000:
		left = 6322
	case 242_489:
		left = 3833
	case 253_000:
		left = 8322
	default:
		t.Fatal("unexpected budget")
	}
	steps := guardPath(t, false, 150, ghostpriv.ActionCallGas)
	if steps[len(steps)-1].gas != left {
		t.Fatal("final refund")
	}
	if EscrowRecommitGas == 253_000 {
		var text strings.Builder
		text.WriteString("-- Generated from a test overlay of the selected node.\nimport NativeCosts\n\nnamespace Ghost.Meter\n\n")
		for _, p := range []struct {
			name  string
			value uint64
		}{
			{"readGas", vars.ColdSloadCostEIP2929}, {"warmGas", vars.WarmStorageReadCostEIP2929},
			{"changeGas", vars.SstoreResetGasEIP2200}, {"createGas", vars.SstoreSetGasEIP2200},
			{"inputGas", vars.TxDataNonZeroGasEIP2028}, {"inputBytes", 32 + ghostpriv.SaltSize + ghostpriv.NoteSize},
			{"baseDivisor", vars.DefaultBaseFeeChangeDenominator},
			{"refundDivisor", vars.RefundQuotientEIP3529}, {"blockLimit", ghost.MaxBlockGasLimit}, {"trialCharge", EscrowRecommitGas},
			{"trialAllowance", ghostpriv.ActionCallGas}, {"trialAction", ghostpriv.GasAction},
		} {
			fmt.Fprintf(&text, "def %s : Nat := %d\n", p.name, p.value)
		}
		writeSteps(&text, "trial", steps)
		text.WriteString("\nend Ghost.Meter\n")
		if err := os.WriteFile(os.Getenv("GHOST_GUARD_TRIAL"), []byte(text.String()), 0600); err != nil {
			t.Fatal(err)
		}
	}
	t.Logf("cost=%d left=%d", EscrowRecommitGas, left)
}
