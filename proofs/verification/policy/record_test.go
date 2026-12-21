// This test is overlaid on the selected node, with an in-memory StateDB.
// It calls the ledger helpers directly. No verifier is replaced or invoked.
package ghostpriv_test

import (
	"fmt"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	p "github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/holiman/uint256"
)

func TestRecordedLedger(t *testing.T) {
	var output strings.Builder
	fmt.Fprint(&output, "-- Emitted by record_test.go against the selected node.\nimport Ledger\n\nnamespace Ghost.Escrow.Observed\n\n")
	must := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	st, err := state.New(types.EmptyRootHash, state.NewDatabase(rawdb.NewMemoryDatabase()), nil)
	must(err)
	policy := common.HexToAddress("0x9152223381943abcde15171819aabbccddeef010")
	owner := common.Address{0x77}
	recipient := common.Address{0x88}
	miner := common.Address{0x99}
	marker := common.Hash{1}
	terms := &p.EscrowSlot{Policy: policy, Out: uint256.NewInt(1000), Height: 27, Timestamp: 1900000000, ParamsHash: common.Hash{0x82}, ActionTag: common.Hash{0x33}, ActionSalt: common.Hash{0x54}, Instr: common.Hash{0x65}}
	salt := [p.SaltSize]byte{7}
	st.SetBalance(owner, uint256.NewInt(1000))
	must(p.ApplyCommit(st, 1, owner, &p.Commit{F: common.Hash{5}, Value: uint256.NewInt(1000), Salt: &salt}))
	record := func(name string) {
		slot, ok := p.ReadEscrowSlot(st, marker)
		if !ok || !slot.Balanced() {
			t.Fatal("invalid or missing slot", name)
		}
		fmt.Fprintf(&output, "def %s : Words :=\n  ⟨", name)
		for i := 0; i < p.EscrowSlotWords; i++ {
			if i != 0 {
				fmt.Fprint(&output, ",\n   ")
			}
			w := st.GetState(ghost.EscrowAccount, p.EscrowSlotKey(marker, byte(i)))
			fmt.Fprintf(&output, "%s", w.Hex())
		}
		a, b := p.Totals(st)
		fmt.Fprintf(&output, "⟩\ndef %sBook : Book := ⟨%s, %s, %s⟩\n", name, a.Dec(), b.Dec(), p.TotalEscrow(st).Dec())
		fmt.Fprintf(&output, "def %sCredits : Nat × Nat := (%s, %s)\n\n", name, st.GetBalance(recipient).Dec(), st.GetBalance(miner).Dec())
	}
	must(p.OpenEscrowSlot(st, marker, terms))
	record("start")
	must(p.PayEscrowSlot(st, 28, policy, marker, recipient, uint256.NewInt(125)))
	record("distributed")
	before := st.Snapshot()
	a := &p.Action{Marker: marker, Debit: uint256.NewInt(15), ExpectedRemaining: uint256.NewInt(875)}
	fee := p.Fee{Total: uint256.NewInt(15), Burn: uint256.NewInt(0), Tip: uint256.NewInt(15)}
	env := &p.BlockEnv{Header: &types.Header{Number: big.NewInt(29), Coinbase: miner, BaseFee: new(big.Int)}}
	_, err = p.SettleAction(st, env, a, fee)
	must(err)
	record("settled")
	call := st.Snapshot()
	must(p.RecommitEscrowSlot(st, 29, policy, marker, common.Hash{0x93}, salt, uint256.NewInt(860), [p.NoteSize]byte{}))
	if err := p.OpenEscrowSlot(st, marker, terms); err == nil {
		t.Fatal("reopened closed marker")
	}
	record("cancelled")
	st.RevertToSnapshot(call)
	record("failedCall")
	st.RevertToSnapshot(before)
	record("rolledBack")
	// A different retained branch includes a partial return and a close.
	must(p.RecommitEscrowSlot(st, 30, policy, marker, common.Hash{0x94}, salt, uint256.NewInt(700), [p.NoteSize]byte{}))
	must(p.CloseEscrowSlot(st, 30, policy, marker))
	record("closed")
	root, err := st.Commit(30, true)
	must(err)
	st, err = state.New(root, st.Database(), nil)
	must(err)
	record("persisted")
	if err := p.PayEscrowSlot(st, 31, policy, marker, recipient, uint256.NewInt(1)); err == nil {
		t.Fatal("payout from closed slot")
	}
	if err := p.OpenEscrowSlot(st, marker, terms); err == nil {
		t.Fatal("forgotten closed marker")
	}
	marker = common.Hash{2}
	st.SetBalance(owner, new(uint256.Int).Set(p.VMax))
	must(p.ApplyCommit(st, 31, owner, &p.Commit{F: common.Hash{6}, Value: new(uint256.Int).Set(p.VMax), Salt: &salt}))
	terms.Out = new(uint256.Int).Set(p.VMax)
	terms.Height = 32
	must(p.OpenEscrowSlot(st, marker, terms))
	record("maximum")
	must(p.PayEscrowSlot(st, 33, policy, marker, recipient, new(uint256.Int).Set(p.VMax)))
	record("maximumPaid")
	fmt.Fprintln(&output, "end Ghost.Escrow.Observed")
	must(os.WriteFile(os.Getenv("GHOST_LEDGER_RECORD"), []byte(output.String()), 0600))
}
