// This file runs in an overlay of the selected node's test package.
package ghostpriv_test

import (
	"bytes"
	"fmt"
	"math/big"
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/params/ghost"
)

const earlyClears = 2

type batchPlan struct {
	calls     int
	words     int
	alternate bool // Return half of each even-numbered slot.
}

// The sender signs one call to an ordinary bookkeeping contract. It
// forwards one calldata slice per funded slot, through the registered
// policy. There is no independently signed transaction for any slice.
func (p batchPlan) sign(t *testing.T) (*fixture, types.Transactions) {
	base := returnFixture(t)
	book := common.Address{0x87}
	if _, exists := base.gspec.Alloc[book]; exists {
		t.Fatal("unexpected test account")
	}
	a := cleanupBook(p.words)
	if p.words > 0 {
		// A separate account can clear two entries in advance. Both
		// histories begin from the same genesis and signed batch.
		prefix := []byte{byte(vm.CALLDATASIZE), byte(vm.PUSH1), 0, byte(vm.JUMPI)}
		prefix = append(prefix, cleanupBook(earlyClears).Code...)
		prefix = append(prefix, byte(vm.STOP), byte(vm.JUMPDEST))
		prefix[2] = byte(len(prefix) - 1)
		a.Code = append(prefix, a.Code...)
	}
	var data []byte
	push := func(n int) {
		if n > 65535 {
			t.Fatal("expected two-byte operand")
		}
		a.Code = append(a.Code, byte(vm.PUSH2), byte(n>>8), byte(n))
	}
	for i := 1; i <= p.calls; i++ {
		amount := actionOut().Uint64()
		if p.alternate && i%2 == 0 {
			amount /= 2
		}
		m := returnMarker(i)
		input := nativeRecommitIn(m, ghosttree.K("ghost/test-return", m[:]), amount, testNote(byte(i)))
		push(len(input))
		push(len(data))
		a.Code = append(a.Code, byte(vm.PUSH1), 0, byte(vm.CALLDATACOPY), byte(vm.PUSH1), 0, byte(vm.PUSH1), 0)
		push(len(input))
		a.Code = append(a.Code, byte(vm.PUSH1), 0, byte(vm.PUSH1), 0, byte(vm.PUSH20))
		a.Code = append(a.Code, actionPolicyA[:]...)
		a.Code = append(a.Code, byte(vm.GAS), byte(vm.CALL), byte(vm.POP))
		data = append(data, input...)
	}
	base.gspec.Alloc[book] = a
	f := newFixture(t, ghost.MaxBlockGasLimit, base.gspec.Alloc)
	txs := types.Transactions{
		f.callTx(keyA, 0, addrB, big.NewInt(1), nil, 21_000),
		f.callTx(keyA, 1, book, new(big.Int), data, 6_000_000),
		f.callTx(keyA, 2, addrB, big.NewInt(1), nil, 21_000),
	}
	if p.words > 0 {
		cleanup := f.callTx(keyC, 0, book, new(big.Int), nil, 50_000)
		txs = append(types.Transactions{cleanup}, txs...)
	}
	return f, txs
}

func (p batchPlan) checkBatch(t *testing.T, st *state.StateDB, rs types.Receipts) {
	t.Helper()
	account := new(big.Int).Sub(startBal, big.NewInt(2))
	prep := new(big.Int).Set(startBal)
	for i, r := range rs {
		if r.Status != types.ReceiptStatusSuccessful || r.EffectiveGasPrice == nil || r.EffectiveGasPrice.Sign() <= 0 {
			t.Fatal("failed or unpriced payment")
		}
		sender := account
		if len(rs) == 4 && i == 0 {
			sender = prep
		}
		if i != len(rs)-2 && len(r.Logs) != 0 {
			t.Fatal("unexpected logs outside the batch")
		}
		sender.Sub(sender, new(big.Int).Mul(new(big.Int).SetUint64(r.GasUsed), r.EffectiveGasPrice))
	}
	if st.GetBalance(addrC).ToBig().Cmp(prep) != 0 || st.GetNonce(addrC) != uint64(len(rs)-3) {
		t.Fatal("wrong cleanup fee or nonce")
	}
	if st.GetBalance(addrA).ToBig().Cmp(account) != 0 || st.GetNonce(addrA) != 3 || st.GetBalance(addrB).ToBig().Cmp(new(big.Int).Add(startBal, big.NewInt(2))) != 0 {
		t.Fatal("sender or recipient changed by the wrong amount")
	}
	logs := 3 * p.calls
	if p.alternate {
		logs -= p.calls / 2
	}
	records, err := ghostpriv.HistoryRecords(rs)
	if err != nil || len(records) != p.calls || coinLeafCount(st) != uint64(p.calls) ||
		len(rs[len(rs)-2].Logs) != logs {
		t.Fatal("unexpected commitment history", len(records), err)
	}
	spent := new(big.Int)
	for j, rec := range records {
		i := j + 1
		m := returnMarker(i)
		amount := actionOut()
		if p.alternate && i%2 == 0 {
			amount.Rsh(amount, 1)
		}
		left := actionOut()
		left.Sub(left, amount)
		slot, ok := ghostpriv.ReadEscrowSlot(st, m)
		if !ok || !slot.Balanced() || slot.Open != !left.IsZero() || !slot.Remaining.Eq(left) || !slot.Recommitted.Eq(amount) {
			t.Fatal("unexpected slot", i)
		}
		leaf := ghostpriv.CommitmentVersion(ghostpriv.SaltedCommitVersion, ghosttree.K("ghost/test-return", m[:]), amount)
		if rec.Kind != ghosttree.Coin || rec.TreeIndex != 0 || rec.Position != uint32(j) || rec.Leaf != leaf ||
			rec.Salt == nil || *rec.Salt != ([ghostpriv.SaltSize]byte{}) || !bytes.Equal(rec.Note[:], testNote(byte(i))) {
			t.Fatal("wrong commitment", i)
		}
		spent.Add(spent, amount.ToBig())
	}
	initial := new(big.Int).Mul(actionOut().ToBig(), big.NewInt(returnSlots+1))
	in, out := totals(st)
	if out.Cmp(initial) != 0 || new(big.Int).Sub(in, out).Cmp(spent) != 0 || new(big.Int).Sub(initial, ghostpriv.TotalEscrow(st).ToBig()).Cmp(spent) != 0 {
		t.Fatal("wrong escrow or hidden total")
	}
}

// First import the history under the current rules, then with the
// batch in a block of its own. The separate limit is only a comparison.
func (p batchPlan) record(t *testing.T, out *strings.Builder, group string, f *fixture, txs types.Transactions, signed [][]byte, fits bool) paymentUse {
	t.Helper()
	check := func(st *state.StateDB, rs types.Receipts) { p.checkBatch(t, st, rs) }
	batch := len(txs) - 2
	rows := replayPayments(t, f, txs, signed, nil, check)
	cuts := []int{batch, batch + 1}
	if !slices.Equal(rows, replayPayments(t, f, txs, signed, cuts, check)) {
		t.Fatal("payment use changed after regrouping")
	}
	fmt.Fprintf(out, "def %s : List Payment := [\n", group)
	var work uint64
	for i, x := range rows {
		var calls, clears uint64
		switch {
		case i == batch:
			calls, clears = uint64(p.calls), uint64(p.words)
			if len(txs) == 4 {
				clears -= earlyClears
			}
		case i == 0 && len(txs) == 4:
			clears = earlyClears
		}
		refund, receipt, weight := x.projection(t, calls, clears)
		if i == batch {
			work = weight
			if (weight <= ghost.MaxBlockGasLimit) != fits || (p.words > 0 && receipt > ghost.MaxBlockGasLimit) {
				t.Fatal("missing indivisible payment boundary", group, receipt, weight)
			}
			t.Logf("%s bytes=%d limit=%d gross=%d refund=%d paid=%d calls=%d receiptsOnly=%d reserved=%d",
				group, len(signed[batch]), x.limit, x.gross, refund, x.paid, x.calls, receipt, weight)
		}
		if i > 0 {
			out.WriteString(",\n")
		}
		fmt.Fprintf(out, "  ⟨%d, ⟨%d, %d, %d⟩⟩", x.limit, x.gross, refund, x.calls)
	}
	out.WriteString("]\n")
	count := 0
	if fits {
		count = 1
	}
	fmt.Fprintf(out, "#guard %s.all fun p => decide (p.bill.calls * recommit ≤ p.bill.gross ∧ p.bill.refund ≤ p.bill.gross / refundDivisor ∧ p.bill.gross ≤ p.limit)\n", group)
	fmt.Fprintf(out, "#guard %s[%d].bill.weight == %d\n", group, batch, work)
	fmt.Fprintf(out, "#guard prefixCount blockLimit blockLimit %s == %d\n", group, batch)
	fmt.Fprintf(out, "#guard prefixCount blockLimit blockLimit (%s.drop %d) == %d\n", group, batch, count)
	fmt.Fprintf(out, "#guard fitsIndividually blockLimit blockLimit %s == %t\n", group, fits)
	return rows[batch]
}

func TestIndivisiblePayments(t *testing.T) {
	var out strings.Builder
	out.WriteString("import Selection\nopen Ghost.Meter\n")
	mixed := batchPlan{calls: 111, words: 84, alternate: true}
	f, txs := mixed.sign(t)
	signed := paymentBytes(t, txs)
	mixed.record(t, &out, "afterCleanup", f, txs, signed, true)
	mixed.record(t, &out, "original", f, txs[1:], signed[1:], false)

	// With only full returns and no bookkeeping, find the greatest
	// uniform allowance compatible with the measured non-return gas.
	full := batchPlan{calls: 112}
	f, txs = full.sign(t)
	x := full.record(t, &out, "fullBatch", f, txs, paymentBytes(t, txs), false)
	const comparison = 258_842
	other := x.gross - x.calls*vm.EscrowRecommitGas
	if x.calls == 0 || x.paid != x.gross || other > ghost.MaxBlockGasLimit {
		t.Fatal("unexpected full return gas", x)
	}
	largest := (ghost.MaxBlockGasLimit - other) / x.calls
	compared := other + x.calls*comparison
	if largest >= comparison || compared <= ghost.MaxBlockGasLimit {
		t.Fatal("missing uniform reservation boundary")
	}
	t.Logf("fullBatch other=%d comparison=%d compared=%d largest=%d", other, comparison, compared, largest)
	out.WriteString("def closingBill := fullBatch[1].bill\n")
	fmt.Fprintf(&out, "#guard closingBill.otherWork == %d && closingBill.refund == 0\n", other)
	fmt.Fprintf(&out, "#guard closingWork + margin == %d && closingBill.reserveAt (closingWork + margin) == %d\n", comparison, compared)
	fmt.Fprintf(&out, "#guard closingBill.maxUniform blockLimit == %d\n", largest)
	fmt.Fprintf(&out, "#guard closingBill.reserveAt %d ≤ blockLimit && blockLimit < closingBill.reserveAt %d\n", largest, largest+1)
	out.WriteString(`example : ∀ rate, closingWork + margin ≤ rate → blockLimit < closingBill.reserveAt rate := by
  have valid : closingBill.valid := by constructor <;> decide
  exact (uniformReservation valid (by decide) blockLimit (closingWork + margin)).2.mpr
    (.inr (by decide))
`)
	if err := os.WriteFile(os.Getenv("GHOST_BATCH_ROWS"), []byte(out.String()), 0600); err != nil {
		t.Fatal(err)
	}
}
