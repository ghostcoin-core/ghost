// This test is overlaid on core/vm of the pinned node. The two passes
// open the same escrow in a fresh in-memory state, using the real factory.
package vm

import (
	"bytes"
	"encoding/hex"
	"fmt"
	"math/big"
	"os"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/holiman/uint256"
)

func TestClientGuardWire(t *testing.T) {
	g := newGuardEnv(t)
	marker := ghosttree.K("ghost/test-client-slot")
	root := common.BytesToHash(bytes.Repeat([]byte{0x26}, 32))
	salt := ghosttree.K("ghost/test-client-slot-salt")
	dest := common.BytesToAddress(bytes.Repeat([]byte{0x99}, 20))
	genesis := common.BytesToHash(bytes.Repeat([]byte{7}, 32))
	const out = 1_000_000_000_000
	const priorDebit = 1234
	slot := &ghostpriv.EscrowSlot{
		Policy: g.guard, Out: uint256.NewInt(out), Height: guardOpenHeight, Timestamp: guardOpenTime,
		ActionTag: ghostpriv.PolicyActionTag(root, salt), ActionSalt: salt,
		ParamsHash: ghosttree.K("ghost/policy-params/v1"), Instr: guardInstr(dest),
	}
	if err := ghostpriv.OpenEscrowSlot(g.state, marker, slot); err != nil {
		t.Fatal(err)
	}
	// A nonzero nonce and distinct remaining, out and action debits
	// distinguish wire positions which coincide on a freshly opened slot.
	if err := ghostpriv.DebitEscrowSlot(g.state, guardOpenHeight+1, g.guard, marker, uint256.NewInt(priorDebit)); err != nil {
		t.Fatal(err)
	}
	slot = g.escrowSlot(marker)
	words := EscrowSlotWords(slot)
	if len(words) != 15*32 || !slot.Balanced() {
		t.Fatal("invalid native slot fixture")
	}
	var fixture bytes.Buffer
	// Exercise each output position independently, including counters that
	// remain zero for the real open Guard slot. Never put this in state.
	accounting := *slot
	accounting.ActionNonce = 7
	accounting.Remaining = uint256.NewInt(71)
	accounting.Out = uint256.NewInt(119)
	accounting.Paid = uint256.NewInt(5)
	accounting.Recommitted = uint256.NewInt(9)
	accounting.ActionDebits = uint256.NewInt(15)
	accounting.Forfeited = uint256.NewInt(19)
	if !accounting.Balanced() {
		t.Fatal("bad accounting fixture")
	}
	for _, field := range [][]byte{marker[:], ghost.GuardCodeHash[:], guardCancelSelector[:], guardReleaseSelector[:], words, EscrowSlotWords(&accounting)} {
		fmt.Fprintln(&fixture, hex.EncodeToString(field))
	}
	if err := os.WriteFile(os.Getenv("GHOST_SLOT_RESULT"), fixture.Bytes(), 0600); err != nil {
		t.Fatal(err)
	}
	file := os.Getenv("GHOST_WALLET_ACTION")
	if file == "" {
		return
	}
	wire, err := os.ReadFile(file)
	if err != nil {
		t.Fatalf("wallet result: %v", err)
	}
	if len(wire) < 69 || !bytes.Equal(wire[32:68], guardReleaseIn(marker)) {
		t.Fatal("wallet release call differs from the native format")
	}
	expected, release, envelope := common.BytesToHash(wire[:32]), wire[32:68], wire[68:]
	openState := g.state.Snapshot()
	env := &ghostpriv.BlockEnv{Header: &types.Header{Number: big.NewInt(guardOpenHeight + 2), Time: guardOpenTime + 60, BaseFee: big.NewInt(3)}, ChainID: big.NewInt(1234), Genesis: genesis}
	// A nil verifier selects the linked production checker.
	a, fee, err := ghostpriv.CheckAction(g.state, env, nil, envelope)
	if err != nil {
		t.Fatalf("client proof rejected: %v", err)
	}
	if a.Marker != marker || a.Nonce != 1 || len(a.Calldata) != 516 || !bytes.Equal(a.Calldata[:4], guardCancelSelector[:]) {
		t.Fatal("action mismatch")
	}
	before := coinLeaves(g.policyEnv)
	if _, err := ghostpriv.SettleAction(g.state, env, a, fee); err != nil {
		t.Fatal(err)
	}
	remaining := new(uint256.Int).Set(g.escrowSlot(marker).Remaining)
	action := &ActionContext{Marker: marker, Policy: g.guard, Debit: a.Debit, Remaining: remaining}
	if _, err := g.cancel(env.Header.Number.Uint64(), env.Header.Time, action, a.Calldata); err != nil {
		t.Fatalf("Guard rejected the client calldata: %v", err)
	}
	after := g.escrowSlot(marker)
	if after.Open || !after.Remaining.IsZero() || !after.Balanced() || !after.Paid.IsZero() ||
		!after.Recommitted.Eq(remaining) || after.ActionDebits.Uint64() != priorDebit+a.Debit.Uint64() ||
		coinLeaves(g.policyEnv) != before+1 || g.balance(dest) != 0 {
		t.Fatal("cancel failed to close and recommit the exact balance")
	}
	receipts := 0
	for _, log := range g.state.Logs() {
		if log.Address != ghosttree.TreeAccount(ghosttree.Coin) || len(log.Topics) == 0 || log.Topics[0] != ghosttree.K(ghostpriv.TagCommitReceipt) {
			continue
		}
		receipts++
		if len(log.Data) != 72+ghostpriv.NoteSize+ghostpriv.SaltSize || common.BytesToHash(log.Data[8:40]) != expected ||
			!new(uint256.Int).SetBytes(log.Data[40:72]).Eq(remaining) ||
			!bytes.Equal(log.Data[72:72+ghostpriv.NoteSize], a.Calldata[132:132+ghostpriv.NoteSize]) ||
			!bytes.Equal(log.Data[72+ghostpriv.NoteSize:], a.Calldata[36:36+ghostpriv.SaltSize]) {
			t.Fatal("recommit receipt differs from the wallet coin")
		}
	}
	if receipts != 1 {
		t.Fatalf("got %d recommit receipts", receipts)
	}
	if _, _, err := ghostpriv.CheckAction(g.state, env, nil, envelope); err == nil {
		t.Fatal("closed slot accepted another action")
	}
	if _, err := g.release(guardFloorHeight, guardFloorTime, policySender, marker); err == nil || g.balance(dest) != 0 {
		t.Fatal("release paid after cancel")
	}
	// Resolve the same open state the other way. Check both deadlines,
	// the exact payout, and that the payment excludes a later cancel.
	g.state.RevertToSnapshot(openState)
	pay := func(height, timestamp uint64) error {
		_, _, err := g.at(height, timestamp, nil, nil).Call(AccountRef(policySender), g.guard, release, policyTestGas, new(uint256.Int))
		return err
	}
	if pay(guardFloorHeight-1, guardFloorTime) == nil || pay(guardFloorHeight, guardFloorTime-1) == nil ||
		g.balance(dest) != 0 || !g.escrowSlot(marker).Open {
		t.Fatal("early release")
	}
	if err := pay(guardFloorHeight, guardFloorTime); err != nil {
		t.Fatal(err)
	}
	paid := g.escrowSlot(marker)
	if paid.Open || !paid.Balanced() || paid.Paid.Uint64() != out-priorDebit ||
		g.balance(dest) != out-priorDebit || coinLeaves(g.policyEnv) != before {
		t.Fatal("incorrect wallet release settlement")
	}
	if pay(guardFloorHeight+1, guardFloorTime+1) == nil || g.balance(dest) != out-priorDebit {
		t.Fatal("duplicate payment")
	}
	if _, _, err := ghostpriv.CheckAction(g.state, env, nil, envelope); err == nil {
		t.Fatal("payment failed to exclude cancellation")
	}
	t.Log("node checked exact cancellation, delayed payment and exclusion in both orders")
}
