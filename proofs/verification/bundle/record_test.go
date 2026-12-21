// Overlay for the pinned node only. Uses the actual fee and gas code.
package ghostpriv_test

import (
	"bytes"
	"errors"
	"fmt"
	"math"
	"math/big"
	"os"
	"testing"

	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/params/ghost"
)

func TestRecordBundleFees(t *testing.T) {
	var out bytes.Buffer
	fmt.Fprintln(&out, "import Schedule\n\nnamespace Ghost.Bundle.Observed")
	fmt.Fprintln(&out, "\ndef gasRows : List (Nat × Nat × Nat × Nat) := [")
	for i, n := range []int{0, 1, 2, 31, 32, 232, 1408} {
		if i != 0 {
			fmt.Fprintln(&out, ",")
		}
		v := types.GhostBundleGas(n)
		fmt.Fprintf(&out, "  (%d, %d, %d, %d)", n, types.GhostBundlePayloadSize(n), v, types.GhostBundleGasCapacity(v))
	}
	fmt.Fprintln(&out, "]")
	for n := 1; n <= types.GhostBundleMaxReveals; n++ {
		v := types.GhostBundleGas(n)
		if types.GhostBundleGasCapacity(v) != n || types.GhostBundleGasCapacity(v-1) != n-1 {
			t.Fatalf("capacity floor at %d", n)
		}
	}
	if types.GhostBundleGasCapacity(math.MaxUint64) != types.GhostBundleMaxReveals || types.GhostBundleGasCapacity(ghost.MaxBlockGasLimit) != 31 {
		t.Fatal("capacity ceiling")
	}
	fmt.Fprintln(&out, "\ndef feeRows : List (Nat × Nat × Option (Nat × Nat × Nat)) := [")
	pow := func(n uint) *big.Int { return new(big.Int).Lsh(big.NewInt(1), n) }
	rows := 0
	for _, ref := range []*big.Int{big.NewInt(0), big.NewInt(7), big.NewInt(8), big.NewInt(19999), big.NewInt(20000), big.NewInt(1_000_000_000), pow(66), pow(230), pow(231), pow(255), pow(256)} {
		quote, err := ghostpriv.WindowFeeGas(ref, ghostpriv.GasPriv)
		if err != nil && !errors.Is(err, ghostpriv.ErrBaseFee) {
			t.Fatal(err)
		}
		inputs := []*big.Int{big.NewInt(0)}
		if err == nil {
			maxBeta := new(big.Int).Div(quote.Total.ToBig(), new(big.Int).SetUint64(ghostpriv.GasPriv))
			inputs = append(inputs, quote.Price.ToBig(), maxBeta, new(big.Int).Add(maxBeta, big.NewInt(1)), pow(255), pow(256))
		}
		for _, beta := range inputs {
			if rows != 0 {
				fmt.Fprintln(&out, ",")
			}
			rows++
			fmt.Fprintf(&out, "  (%s, %s, ", ref, beta)
			if err != nil {
				fmt.Fprint(&out, "none)")
				continue
			}
			split, fail := quote.CoverGas(beta, ghostpriv.GasPriv)
			if fail != nil {
				if !errors.Is(fail, ghostpriv.ErrRevealCover) {
					t.Fatal(fail)
				}
				fmt.Fprint(&out, "none)")
			} else {
				fmt.Fprintf(&out, "some (%s, %s, %s))", split.Total.Dec(), split.Burn.Dec(), split.Tip.Dec())
			}
		}
	}
	fmt.Fprintln(&out, "]\n\nend Ghost.Bundle.Observed")
	if err := os.WriteFile(os.Getenv("GHOST_BUNDLE_RECORD"), out.Bytes(), 0600); err != nil {
		t.Fatal(err)
	}
}
