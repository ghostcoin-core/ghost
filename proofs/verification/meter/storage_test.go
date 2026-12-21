// Test overlay for the selected node. Quote the same state changes with
// the VM's storage calculator. Native escrow operations pay a flat fee.
package vm

import (
	"fmt"
	"math/big"
	"os"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/params/vars"
	"github.com/holiman/uint256"
)

// Measure the gross cost on a copy. A contract has access to its address
// before SSTORE, but its first key access can still be cold. In particular,
// a dirty native word need not be in the transaction's slot access list.
func quoteGuardWord(t *testing.T, before *state.StateDB, addr common.Address, key, value common.Hash, warm bool) uint64 {
	t.Helper()
	st := before.Copy()
	if _, present := st.SlotInAccessList(addr, key); present {
		t.Fatal("expected a cold storage slot")
	}
	st.AddAddressToAccessList(addr)
	if warm {
		st.AddSlotToAccessList(addr, key)
	}
	contract := NewContract(AccountRef(addr), AccountRef(addr), new(uint256.Int), ghostpriv.ActionCallGas)
	stack := newstack()
	defer returnStack(stack)
	stack.push(new(uint256.Int).SetBytes(value[:]))
	stack.push(new(uint256.Int).SetBytes(key[:]))
	cost, err := gasSStoreEIP3529(&EVM{StateDB: st}, contract, stack, nil, 0)
	if err != nil {
		t.Fatal(err)
	}
	return cost
}

func TestGuardStoragePricing(t *testing.T) {
	var output string
	for _, debit := range []uint64{1, 150, 500, 999} {
		g := newGuardCancelSetup(t)
		g.state.Finalise(true)
		before := g.state.Copy()
		action := g.settle(g.marker, debit)
		g.tx = &TxContext{Origin: ghost.ActionCallerAddress, GasPrice: new(big.Int)}
		vm := g.at(guardOpenHeight+1, guardOpenTime+30, action, nil)
		caller := ghost.ActionCallerAddress
		g.state.Prepare(true, true, caller, common.Address{}, &g.guard, vm.ActivePrecompiles(), nil)
		afterDebit := g.state.Copy()
		_, left, err := vm.EVM.Call(AccountRef(caller), g.guard, g.input(1000-debit), ghostpriv.ActionCallGas, new(uint256.Int))
		slot := g.escrowSlot(g.marker)
		if err != nil || slot.Open || !slot.Balanced() || slot.Recommitted.Uint64() != 1000-debit || slot.ActionDebits.Uint64() != debit || coinLeaves(g.policyEnv) != 1 {
			t.Fatal("expected an authorized cancellation", debit, err)
		}
		var cold, warm, create uint64
		for i := 0; i <= ghostpriv.EscrowSlotWords; i++ {
			addr, key := ghost.EscrowAccount, ghostpriv.EscrowSlotKey(g.marker, byte(i))
			if i == ghostpriv.EscrowSlotWords {
				addr, key = ghost.PrivTotalsAccount, ghosttree.Slot(ghostpriv.SlotTotalEscrow)
			}
			a, b, c := before.GetState(addr, key), afterDebit.GetState(addr, key), g.state.GetState(addr, key)
			if a != before.GetCommittedState(addr, key) || a != afterDebit.GetCommittedState(addr, key) {
				t.Fatal("wrong start of transaction", i)
			}
			repeated := i == 0 || i == 1 || i == ghostpriv.EscrowSlotWords
			if (a != b) != (repeated || i == 3) || (a != b && b != c) != repeated {
				t.Fatal("unexpected debit and return writes", i)
			}
			if i == 3 {
				if a != (common.Hash{}) || b == (common.Hash{}) {
					t.Fatal("first positive debit must create a word")
				}
				create = quoteGuardWord(t, before, addr, key, b, false)
			}
			if repeated {
				if _, present := g.state.SlotInAccessList(addr, key); present {
					t.Fatal("native changed the access list")
				}
				price := quoteGuardWord(t, afterDebit, addr, key, c, false)
				accessed := quoteGuardWord(t, afterDebit, addr, key, c, true)
				if i != 0 && (cold != price || warm != accessed) {
					t.Fatal("inconsistent repeated word cost")
				}
				cold, warm = price, accessed
			}
		}
		// Only the format of the action result is needed for the log charge.
		a := &ghostpriv.Action{Marker: g.marker, Debit: uint256.NewInt(debit)}
		n := len(g.state.Logs())
		ghostpriv.WriteActionResult(g.state, guardOpenHeight+1, a, true, ghostpriv.ActionCallGas-left, nil)
		logs := g.state.Logs()
		if len(logs) != n+1 || len(logs[n].Topics) != 2 || logs[n].Topics[0] != ghosttree.K(ghostpriv.TagActionResult) || logs[n].Topics[1] != g.marker {
			t.Fatal("wrong action result")
		}
		input := recommitIn(g.marker, common.Hash{3}, g.salt, 1000-debit, escrowNote(7, ghostpriv.NoteSize))
		if len(input) != escrowRecommitInputSize || escrowNativeGas(input) != EscrowRecommitGas {
			t.Fatal("unexpected native input")
		}
		record := fmt.Sprintf("-- Compared with the pinned VM's storage gas calculator.\nnamespace Ghost.Meter\n\ndef firstDebitWord : Nat := %d\ndef coldRepeat : Nat := %d\ndef warmRepeat : Nat := %d\ndef actionLogBytes : Nat := %d\ndef callBytes : Nat := %d\ndef coldAccount : Nat := %d\ndef debitSlots : Nat := %d\n\nend Ghost.Meter\n", create, cold, warm, len(logs[n].Data), len(input), vars.ColdAccountAccessCostEIP2929, ghostpriv.EscrowSlotWords)
		if output != "" && output != record {
			t.Fatal("inconsistent debit charges")
		}
		output = record
	}
	if err := os.WriteFile(os.Getenv("GHOST_GUARD_STORAGE"), []byte(output), 0600); err != nil {
		t.Fatal(err)
	}
}
