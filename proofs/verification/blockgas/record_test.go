// Compiled in the selected core package. These tests isolate the actual
// uint64 pool, native receipt constructor and charged-gas helper. They do
// not submit transactions or stand in for any proof verifier.
package core

import (
	"fmt"
	"math"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
)

func TestBlockGasProjection(t *testing.T) {
	var pools, receipts []string
	for _, n := range []uint64{0, 1, 2, 21000, 1000000, 1 << 32, 1 << 63, math.MaxUint64 - 1, math.MaxUint64} {
		for _, amount := range []uint64{0, 1, n / 2, n, math.MaxUint64} {
			for _, back := range []uint64{0, amount / 2, amount} {
				gp := new(GasPool).AddGas(n)
				var used uint64
				err := gp.SubGas(amount)
				if err == nil {
					gp.AddGas(back)
					st := StateTransition{initialGas: amount, gasRemaining: back}
					used = st.gasUsed()
				} else if err != ErrGasLimitReached {
					t.Fatal(err)
				}
				pools = append(pools, fmt.Sprintf("  ⟨%d,%d,%d,%t,%d,%d⟩", n, amount, back, err == nil, gp.Gas(), used))
			}
		}
	}
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	st, err := state.New(types.EmptyRootHash, state.NewDatabase(db), nil)
	if err != nil {
		t.Fatal(err)
	}
	cfg := ghostAccountTestConfig()
	hdr := &types.Header{Number: big.NewInt(2), BaseFee: big.NewInt(1), GasLimit: math.MaxUint64}
	bundle := make([]byte, types.GhostBundleHeaderSize)
	bundle[11] = 3
	for i, tx := range []*types.Transaction{
		types.NewTx(&types.GhostRevealTx{}),
		types.NewTx(&types.GhostRevealTx{Payload: make([]byte, types.GhostRevealV1PayloadSize)}),
		types.NewTx(&types.GhostDataRevealTx{}),
		types.NewTx(&types.GhostPolicyRevealTx{}),
		types.NewTx(&types.GhostBundleTx{Payload: bundle}),
		types.NewTx(&types.GhostPublicRootTx{}),
	} {
		gas := tx.Gas()
		for _, prior := range []uint64{0, 5, 1 << 32, math.MaxUint64 - gas} {
			st.SetTxContext(tx.Hash(), i)
			used := prior
			r := ghostNativeReceipt(cfg, st, hdr, common.Hash{}, tx, gas, &used)
			if r.CumulativeGasUsed != used || r.TransactionIndex != uint(i) || r.TxHash != tx.Hash() {
				t.Fatal("wrong receipt metadata")
			}
			receipts = append(receipts, fmt.Sprintf("  ⟨%d,%d,%d,⟨%d,%t,%d,%d⟩⟩", tx.Type(), gas, prior, r.Type, r.Status == types.ReceiptStatusSuccessful, r.GasUsed, used))
		}
	}
	out := "-- Observed by TestBlockGasProjection on the selected node.\nimport BlockGasFixtures\n\nnamespace Ghost.BlockGas\n\ndef poolRows : List PoolRow := [\n" + strings.Join(pools, ",\n") + "]\n\ndef receiptRows : List ReceiptRow := [\n" + strings.Join(receipts, ",\n") + "]\n\nend Ghost.BlockGas\n"
	if err := os.WriteFile(os.Getenv("GAS_ROWS"), []byte(out), 0600); err != nil {
		t.Fatal(err)
	}
}
