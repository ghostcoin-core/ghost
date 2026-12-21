// Runs in the selected node's account and escrow test package.
package ghostpriv_test

import (
	"bytes"
	"math/big"
	"os"
	"path/filepath"
	"strconv"
	"testing"

	"github.com/ethereum/go-ethereum/core"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
)

// Compare the same signed bytes under the two test schedules. An outer
// transaction receipt alone cannot show that the policy returned funds.
func TestSignedReturnBudget(t *testing.T) {
	if strconv.FormatUint(vm.EscrowRecommitGas, 10) != os.Getenv("GHOST_RETURN_CHARGE") {
		t.Fatal("wrong return charge")
	}
	folder := os.Getenv("GHOST_RETURN_ROWS")
	if !filepath.IsAbs(folder) {
		t.Fatal("missing test directory")
	}
	for _, partial := range []bool{false, true} {
		file := "complete"
		mix := returnMix{closed: 1}
		amount := actionOut().Uint64()
		if partial {
			file = "partial"
			mix = returnMix{partial: 1}
			amount /= 2
		}
		f := returnFixture(t)
		marker := returnMarker(1)
		input := nativeRecommitIn(marker, ghosttree.K("ghost/test-return", marker[:]), amount, testNote(1))
		saved := filepath.Join(folder, file)
		const budget = 36000 + 31000
		if vm.EscrowRecommitGas == 31000 {
			signed, err := f.callTx(keyA, 0, actionPolicyA, new(big.Int), input, budget).MarshalBinary()
			if err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(saved, signed, 0600); err != nil {
				t.Fatal(err)
			}
		}
		signed, err := os.ReadFile(saved)
		if err != nil {
			t.Fatal(err)
		}
		tx := new(types.Transaction)
		if err := tx.UnmarshalBinary(signed); err != nil {
			t.Fatal(err)
		}
		if tx.Gas() != accountExtraGas+budget || !bytes.Equal(tx.Data(), input) {
			t.Fatal("changed return authorization")
		}
		blocks, _ := f.generate(1, func(_ int, b *core.BlockGen) { b.AddTx(tx) })
		chain := f.newChain()
		f.insert(chain, blocks)
		block := chain.GetBlockByNumber(1)
		if block == nil || block.Hash() != blocks[0].Hash() || len(block.Transactions()) != 1 {
			t.Fatal("missing payment")
		}
		got, err := block.Transactions()[0].MarshalBinary()
		if err != nil || !bytes.Equal(got, signed) {
			t.Fatal("changed signed bytes")
		}
		st, err := chain.State()
		if err != nil {
			t.Fatal(err)
		}
		rs := chain.GetReceiptsByHash(block.Hash())
		if len(rs) != 1 || rs[0].TxHash != tx.Hash() || rs[0].Status != types.ReceiptStatusSuccessful {
			t.Fatal("expected an accepted forwarding transaction")
		}
		switch vm.EscrowRecommitGas {
		case 31000:
			mix.check(t, st, rs)
		case 260000:
			slot, ok := ghostpriv.ReadEscrowSlot(st, marker)
			r := rs[0]
			if !ok || !slot.Open || !slot.Balanced() || !slot.Remaining.Eq(actionOut()) ||
				!slot.Recommitted.IsZero() || len(r.Logs) != 0 || coinLeafCount(st) != 0 {
				t.Fatal("expected the fixed limit to prevent the return")
			}
			fee := new(big.Int).Mul(new(big.Int).SetUint64(r.GasUsed), r.EffectiveGasPrice)
			if fee.Sign() <= 0 || r.GasUsed > tx.Gas() || st.GetNonce(addrA) != 1 ||
				st.GetBalance(addrA).ToBig().Cmp(new(big.Int).Sub(startBal, fee)) != 0 {
				t.Fatal("unexpected fee for the forwarding transaction")
			}
		default:
			t.Fatal("unrecognized schedule")
		}
	}
}
