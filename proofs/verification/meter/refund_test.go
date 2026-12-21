// Runs in the selected node's core package through a Go test overlay.
package core

import (
	"fmt"
	"math/big"
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/params/vars"
)

// Exercise the real refund step with a synthetic refund counter. The
// resource allowance must never be taken from the account or gas pool.
func TestReturnRefund(t *testing.T) {
	var out strings.Builder
	out.WriteString("import Refunds\nopen Ghost.Meter\n")
	const price = 7
	payer := common.Address{0x01}
	for _, calls := range []uint64{0, 1, 18, 115, 116} {
		native := calls * vm.EscrowRecommitGas
		for _, other := range []uint64{0, 94349, 197003} {
			gross := native + other
			q := vars.RefundQuotientEIP3529
			counters := []uint64{0, other / q, other/q + 1, gross / q, gross/q + 1}
			slices.Sort(counters)
			for _, counter := range slices.Compact(counters) {
				db, err := state.New(types.EmptyRootHash, state.NewDatabase(rawdb.NewMemoryDatabase()), nil)
				if err != nil {
					t.Fatal(err)
				}
				db.AddRefund(counter)
				const unused = 4001
				signed := gross + unused
				pool := new(GasPool).AddGas(ghost.MaxBlockGasLimit)
				if err := pool.SubGas(signed); err != nil {
					t.Fatal(err)
				}
				st := StateTransition{
					state: db, gp: pool, initialGas: signed, gasRemaining: unused,
					msg: &Message{From: payer, GasPrice: big.NewInt(price), GasLimit: signed},
				}
				refund := st.refundGas(q)
				net := st.gasUsed()
				if refund != min(counter, gross/q) || net != gross-refund || pool.Gas() != ghost.MaxBlockGasLimit-net ||
					db.GetBalance(payer).ToBig().Cmp(new(big.Int).SetUint64((unused+refund)*price)) != 0 {
					t.Fatal("refund disagrees with the payment or gas pool", gross, counter)
				}
				// Sum the gross return budget and only the unrelated work left
				// after giving that work its allowed portion of the refund.
				capacity := calls*260000 + other - min(refund, other/q)
				fmt.Fprintf(&out, "#guard reserved %d %d %d == %d && min %d (%d / refundDivisor) == %d\n",
					gross, refund, calls, capacity, counter, gross, refund)
			}
		}
	}
	if err := os.WriteFile(os.Getenv("GHOST_REFUND_ROWS"), []byte(out.String()), 0600); err != nil {
		t.Fatal(err)
	}
}
