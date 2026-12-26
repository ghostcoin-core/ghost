// Exercise only monetary effects once admission has succeeded. Capture
// balance operands at the journal boundary, and raw counter deltas at the
// storage boundary. No signatures, spend proof or produced block is used.
package ghostpriv

import (
	"fmt"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus/ghostrules"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/ethdb/pebble"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/holiman/uint256"
)

type valueTrace struct {
	*state.StateDB
	ops []string
}

func (v *valueTrace) balance(name string, a common.Address, n *uint256.Int) {
	v.ops = append(v.ops, fmt.Sprintf(".%s %s %s", name, new(big.Int).SetBytes(a[:]), n.Dec()))
}

func (v *valueTrace) AddBalance(a common.Address, n *uint256.Int) {
	v.balance("add", a, n)
	v.StateDB.AddBalance(a, n)
}

func (v *valueTrace) SubBalance(a common.Address, n *uint256.Int) {
	v.balance("sub", a, n)
	v.StateDB.SubBalance(a, n)
}

func (v *valueTrace) SetState(a common.Address, k, n common.Hash) {
	if a == ghost.PrivTotalsAccount {
		delta := new(big.Int).Sub(n.Big(), v.GetState(a, k).Big())
		var name string
		switch k {
		case ghosttree.Slot(SlotTotalIn):
			name = "credit"
		case ghosttree.Slot(SlotTotalOut):
			name = "release"
		case ghosttree.Slot(SlotTotalEscrow):
			name = "lock"
			if delta.Sign() <= 0 {
				delta.Neg(delta)
				name = "take"
			}
		default:
			panic("unexpected accounting slot")
		}
		if delta.Sign() < 0 {
			panic("decreasing cumulative counter")
		}
		v.ops = append(v.ops, fmt.Sprintf(".post (.%s (words %s))", name, delta))
	}
	v.StateDB.SetState(a, k, n)
}

func TestValuePostings(t *testing.T) {
	must := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	path := t.TempDir()
	open := func(root common.Hash) (*valueTrace, func(), state.Database) {
		disk, err := pebble.New(path, 16, 16, "", false, false)
		must(err)
		store := rawdb.NewDatabase(disk)
		db := state.NewDatabase(store)
		st, err := state.New(root, db, nil)
		must(err)
		return &valueTrace{StateDB: st}, func() {
			must(db.TrieDB().Close())
			must(store.Close())
		}, db
	}
	st, closeDB, db := open(types.EmptyRootHash)
	defer func() { closeDB() }()
	payer := common.HexToAddress("0x770001")
	payee := common.HexToAddress("0x880002")
	miner := common.HexToAddress("0x990003")
	policy := common.HexToAddress("0xa10004")
	key := common.Hash{0x35}
	salt := [SaltSize]byte{9}
	read := func() string {
		t.Helper()
		in, out := Totals(st)
		held := TotalEscrow(st)
		if slot, ok := ReadEscrowSlot(st, key); ok {
			if !slot.Balanced() || !held.Eq(slot.Remaining) {
				t.Fatal("slot")
			}
		} else if !held.IsZero() {
			t.Fatal("missing slot")
		}
		if _, err := Hidden(st); err != nil {
			t.Fatal(err)
		}
		return fmt.Sprintf("⟨%s,%s,%s,%s,%s,%s⟩", st.GetBalance(payer).Dec(),
			st.GetBalance(payee).Dec(), st.GetBalance(miner).Dec(), in.Dec(), out.Dec(), held.Dec())
	}
	var output strings.Builder
	fmt.Fprintln(&output, "import ValueTrace\n\nnamespace Ghost.ValueFlow")
	fmt.Fprintln(&output, "\nopen Ghost.TotalWords (words)")
	fmt.Fprintf(&output, "\ndef observedGenesis : Counts := %s\n", read())
	fmt.Fprintln(&output, "\ndef observedWrites : List Record := [")
	count := 0
	step := func(keep bool, height uint64, apply func()) {
		t.Helper()
		st.ops = nil
		before := read()
		snap := st.Snapshot()
		logs := len(st.Logs())
		root := st.Copy().IntermediateRoot(true)
		apply()
		staged := read()
		ops := strings.Join(st.ops, ", ")
		if !keep {
			st.RevertToSnapshot(snap)
			if read() != before || root != st.Copy().IntermediateRoot(true) || len(st.Logs()) != logs {
				t.Fatal("rollback", count)
			}
		}
		final := read()
		if height != 0 {
			digest, err := st.Commit(height, true)
			must(err)
			must(db.TrieDB().Commit(digest, false))
			closeDB()
			st, closeDB, db = open(digest)
			if read() != final {
				t.Fatal("reopen", height)
			}
		}
		if count != 0 {
			fmt.Fprintln(&output, ",")
		}
		fmt.Fprintf(&output, "  ⟨[%s],\n    %s,\n    %s⟩", ops, staged, read())
		count++
	}
	reward := func(h uint64, a common.Address) { st.AddBalance(a, ghostrules.Launch30s().BlockReward(h)) }
	U := uint256.NewInt
	env := func(h int64, m common.Address) *BlockEnv {
		return &BlockEnv{Header: &types.Header{Number: big.NewInt(h), Coinbase: m}}
	}
	fee := Fee{Total: U(10), Burn: U(7), Tip: U(3)}
	commit := func() {
		must(ApplyCommit(st, 2, payer, &Commit{F: common.Hash{1}, Salt: &salt, Value: U(1000), Tag: ghosttree.LookupTag{1}}))
		must(ApplyDataCommit(st, 2, payer, &DataCommit{F: common.Hash{2}, Salt: &salt, Tag: ghosttree.LookupTag{2}}))
	}
	withdraw := func(i byte, to common.Address) {
		r := &Reveal{Version: RevealVersion, Marker: common.Hash{i}, Remainder: common.Hash{i, 7},
			RemainderTag: ghosttree.LookupTag{i}, Recipient: to, Out: U(90), Fee: U(10)}
		must(applyCheckedReveal(st, env(3, miner), r, fee))
	}
	lock := func() { must(OpenEscrowSlot(st, key, &EscrowSlot{Policy: policy, Out: U(800), Height: 3})) }
	pay := func() { must(PayEscrowSlot(st, 4, policy, key, payee, U(125))) }
	recommit := func() { must(RecommitEscrowSlot(st, 4, policy, key, common.Hash{8}, salt, U(150), [NoteSize]byte{})) }
	debit := func() {
		_, err := SettleAction(st, env(4, miner), &Action{Marker: key, Debit: U(10), ExpectedRemaining: U(525)}, fee)
		must(err)
	}
	closeSlot := func() { must(CloseEscrowSlot(st, 5, policy, key)) }
	step(true, 1, func() { reward(1, payer) })
	step(false, 0, commit)
	step(true, 0, commit)
	step(true, 2, func() { reward(2, payee) })
	step(false, 0, func() { withdraw(3, payee); withdraw(4, miner); lock() })
	step(true, 0, func() { withdraw(3, payee) })
	step(true, 0, func() { withdraw(4, miner) })
	step(true, 0, lock)
	step(true, 3, func() { reward(3, miner) })
	step(false, 0, func() { pay(); recommit(); debit() })
	step(true, 0, pay)
	step(true, 0, recommit)
	step(true, 0, debit)
	step(true, 4, func() { reward(4, payer) })
	step(false, 0, closeSlot)
	step(true, 0, closeSlot)
	step(true, 5, func() { reward(5, payee) })
	fmt.Fprintln(&output, "]\n\nend Ghost.ValueFlow")
	must(os.WriteFile(os.Getenv("GHOST_VALUE_RECORD"), []byte(output.String()), 0600))
}
