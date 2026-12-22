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
	"github.com/ethereum/go-ethereum/core"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/params/types/genesisT"
	"github.com/ethereum/go-ethereum/params/vars"
)

// An ordinary contract clears its own bookkeeping and forwards one
// payment to the same registered policy as the block tests. The policy
// and the protected slot stay unchanged in the genesis allocation.
func paymentBook(t *testing.T, words int) genesisT.GenesisAccount {
	account := genesisT.GenesisAccount{Balance: new(big.Int), Storage: make(map[common.Hash]common.Hash)}
	for j := 0; j < words; j++ {
		account.Storage[ghosttree.Slot(uint64(j))] = ghosttree.Slot(1)
		account.Code = append(account.Code, byte(vm.PUSH1), 0, byte(vm.PUSH1), byte(j), byte(vm.SSTORE))
	}
	forward := forwarderPolicyCode(false)
	native := []byte{byte(vm.PUSH1), 0x60, byte(vm.PUSH4)}
	toPolicy := append([]byte{byte(vm.PUSH20)}, actionPolicyA[:]...)
	if bytes.Count(forward, native) != 1 {
		t.Fatal("unexpected test forwarder")
	}
	account.Code = append(account.Code, bytes.Replace(forward, native, append(toPolicy, byte(vm.PUSH4)), 1)...)
	return account
}

type paymentUse struct {
	limit, gross, counter, paid, calls uint64
}

type paymentTrace struct {
	callTracer
	t       *testing.T
	db      vm.StateDB
	current paymentUse
	rows    []paymentUse
}

func (p *paymentTrace) CaptureTxStart(gas uint64) {
	p.callTracer = callTracer{}
	p.current = paymentUse{limit: gas}
}

func (p *paymentTrace) CaptureTxEnd(left uint64) {
	if p.starts != 1 || p.gas > p.current.limit || p.used > p.gas || left > p.current.limit || p.current.calls != 1 {
		p.t.Fatal("unexpected payment trace")
	}
	p.current.paid = p.current.limit - left
	p.current.gross = p.current.limit - p.gas + p.used
	p.rows = append(p.rows, p.current)
}

func (p *paymentTrace) CaptureEnter(op vm.OpCode, from, to common.Address, input []byte, gas uint64, value *big.Int) {
	if to == ghost.EscrowNativeAddress && bytes.HasPrefix(input, vm.EscrowRecommitSelector[:]) && gas >= vm.EscrowRecommitGas {
		p.current.calls++
	}
}

func (p *paymentTrace) CaptureStart(e *vm.EVM, from, to common.Address, create bool, in []byte, gas uint64, value *big.Int) {
	p.callTracer.CaptureStart(e, from, to, create, in, gas, value)
	p.db = e.StateDB
}

func (p *paymentTrace) CaptureEnd(output []byte, used uint64, err error) {
	if err != nil {
		p.t.Fatal(err)
	}
	p.callTracer.CaptureEnd(output, used, err)
	p.current.counter = p.db.GetRefund()
	p.db = nil
}

func signedPayments(t *testing.T, words []int) (*fixture, types.Transactions) {
	base := returnFixture(t)
	for i, n := range words {
		book := common.Address{0x87, byte(i)}
		if _, exists := base.gspec.Alloc[book]; exists {
			t.Fatal("unexpected test account")
		}
		base.gspec.Alloc[book] = paymentBook(t, n)
	}
	f := newFixture(t, ghost.MaxBlockGasLimit, base.gspec.Alloc)
	var txs types.Transactions
	for i := range words {
		amount := actionOut().Uint64()
		if i%2 == 1 {
			amount /= 2
		}
		marker := returnMarker(i + 1)
		input := nativeRecommitIn(marker, ghosttree.K("ghost/test-return", marker[:]), amount, testNote(byte(i+1)))
		txs = append(txs, f.callTx(keyA, uint64(i), common.Address{0x87, byte(i)}, new(big.Int), input, 220_000))
	}
	return f, txs
}

// Check both assembly and import. A split moves only the last payment.
// The sender can pay a different base fee in the next block.
func applyPayments(t *testing.T, f *fixture, txs types.Transactions, signed [][]byte, first int) []paymentUse {
	parts := []types.Transactions{txs[:first]}
	if first < len(txs) {
		parts = append(parts, txs[first:])
	}
	build, read := &paymentTrace{t: t}, &paymentTrace{t: t}
	blocks, _ := f.generate(len(parts), func(i int, g *core.BlockGen) {
		for _, tx := range parts[i] {
			g.AddTxWithVMConfig(tx, vm.Config{Tracer: build})
		}
	})
	chain, err := core.NewBlockChain(rawdb.NewMemoryDatabase(), nil, f.gspec, nil, f.engine, vm.Config{Tracer: read}, nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer chain.Stop()
	f.insert(chain, blocks)
	if len(read.rows) != len(txs) || !slices.Equal(read.rows, build.rows) {
		t.Fatal("payment metering changed on import")
	}
	var all types.Receipts
	for i, b := range blocks {
		block := chain.GetBlockByNumber(uint64(i + 1))
		if block == nil || block.Hash() != b.Hash() || len(block.Transactions()) != len(parts[i]) {
			t.Fatal("missing block")
		}
		rs := chain.GetReceiptsByHash(b.Hash())
		if len(rs) != len(parts[i]) {
			t.Fatal("missing receipts")
		}
		var paid uint64
		for j, r := range rs {
			k := len(all)
			after, err := block.Transactions()[j].MarshalBinary()
			if err != nil || !bytes.Equal(signed[k], after) || r.TxHash != txs[k].Hash() || read.rows[k].limit != txs[k].Gas() || read.rows[k].paid != r.GasUsed {
				t.Fatal("changed authorization or charge", k)
			}
			paid += r.GasUsed
			all = append(all, r)
		}
		if paid != b.GasUsed() {
			t.Fatal("block gas changed")
		}
	}
	st, err := chain.State()
	if err != nil {
		t.Fatal(err)
	}
	mix := returnMix{closed: (len(txs) + 1) / 2, partial: len(txs) / 2}
	mix.check(t, st, all)
	for _, tx := range txs {
		book := *tx.To()
		for key := range f.gspec.Alloc[book].Storage {
			if st.GetState(book, key) != (common.Hash{}) {
				t.Fatal("bookkeeping not cleared")
			}
		}
	}
	return read.rows
}

func TestRefundedPayments(t *testing.T) {
	var out strings.Builder
	out.WriteString("import Selection\nopen Ghost.Meter\n")
	const full = 260_000
	q := vars.RefundQuotientEIP3529
	varied := []int{0, 0, 1, 1, 5, 5, 6, 6, 7, 7, 8, 8, 16, 16}
	for _, words := range [][]int{varied, slices.Repeat([]int{7}, 83)} {
		f, txs := signedPayments(t, words)
		signed := make([][]byte, len(txs))
		for i, tx := range txs {
			data, err := tx.MarshalBinary()
			if err != nil {
				t.Fatal(err)
			}
			signed[i] = data
		}
		rows := applyPayments(t, f, txs, signed, len(txs))
		var reserved, receiptsOnly, paid uint64
		var included int
		group := fmt.Sprintf("payments%d", len(txs))
		fmt.Fprintf(&out, "def %s : List Payment := [\n", group)
		for i, x := range rows {
			refund := min(x.counter, x.gross/q)
			if x.counter != uint64(words[i])*4800 || x.gross < vm.EscrowRecommitGas || x.gross-refund != x.paid {
				t.Fatal("unexpected refund", i, x)
			}
			other := x.gross - vm.EscrowRecommitGas
			weight := full + other - min(refund, other/q)
			if paid+x.limit > ghost.MaxBlockGasLimit {
				t.Fatal("insufficient ordinary gas")
			}
			paid += x.paid
			reserved += weight
			receiptsOnly += x.paid + full - vm.EscrowRecommitGas
			if reserved <= ghost.MaxBlockGasLimit {
				included++
			}
			if i != 0 {
				out.WriteString(",\n")
			}
			fmt.Fprintf(&out, "  ⟨%d, ⟨%d, %d, 1⟩⟩", x.limit, x.gross, refund)
		}
		out.WriteString("]\n")
		fmt.Fprintf(&out, "#guard %s.length == %d\n", group, len(txs))
		fmt.Fprintf(&out, "#guard %s.all fun p => decide (p.bill.calls * recommit ≤ p.bill.gross ∧ p.bill.refund ≤ p.bill.gross / refundDivisor ∧ p.bill.gross ≤ p.limit)\n", group)
		fmt.Fprintf(&out, "#guard prefixCount blockLimit blockLimit %s == %d\n", group, included)
		// The next signed gas limit still governs when storage has room.
		next := rows[0].paid + rows[1].limit
		fmt.Fprintf(&out, "#guard prefixCount %d blockLimit %s == 1 && prefixCount %d blockLimit %s == 2\n", next-1, group, next, group)
		fmt.Fprintf(&out, "#guard (%s.map Payment.paid).sum == %d && (%s.map (fun p => p.bill.weight)).sum == %d\n", group, paid, group, reserved)
		t.Logf("payments=%d paid=%d receiptsOnly=%d reserved=%d fit=%d", len(txs), paid, receiptsOnly, reserved, included)
		if len(txs) == 83 {
			if receiptsOnly > ghost.MaxBlockGasLimit || included != 82 || reserved-receiptsOnly != 83*6200 {
				t.Fatal("missing block boundary")
			}
			if !slices.Equal(rows, applyPayments(t, f, txs, signed, included)) {
				t.Fatal("transaction use changed after split")
			}
		} else if included != len(txs) {
			t.Fatal("expected small group to fit")
		}
	}
	if err := os.WriteFile(os.Getenv("GHOST_PAYMENT_ROWS"), []byte(out.String()), 0600); err != nil {
		t.Fatal(err)
	}
}
