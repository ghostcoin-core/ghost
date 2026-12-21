package ghostrules

import (
	"bytes"
	"fmt"
	"math"
	"os"
	"testing"
)

// Record the first height paid at the floor and samples on each side
// of the fixed-point, quotient, cap and shift boundaries.
func TestRecordRewards(t *testing.T) {
	var out bytes.Buffer
	fmt.Fprintln(&out, "import Recipe\n\nnamespace Ghost.Emission.Observed")
	for i, p := range []Params{Launch30s(), Launch60s()} {
		name := []string{"fast", "slow"}[i]
		span := EmissionHalfLife / p.BlockTime
		lo, hi := uint64(1), 6*span+1
		for hi-lo > 1 {
			mid := lo + (hi-lo)/2
			if p.BlockReward(mid).Eq(p.TailReward) {
				hi = mid
			} else {
				lo = mid
			}
		}
		if !p.BlockReward(lo).Gt(p.TailReward) || !p.BlockReward(hi).Eq(p.TailReward) {
			t.Fatal("tail boundary")
		}
		fmt.Fprintf(&out, "\ndef %sTail : Nat := %d\n", name, hi)
		fmt.Fprintf(&out, "\ndef %sRows : List (Nat × Nat) := [\n", name)
		for j, h := range []uint64{
			0, 1, 2, span / 2, span - 1, span, span + 1, span + 2, 2 * span, 2*span + 1, 5*span + 1,
			lo - 1, lo, hi, hi + 1, 6*span + 1, 127 * span, 128 * span, 128*span + 1, 255 * span, 255*span + 1,
			256*span + 1, math.MaxUint64 - 1, math.MaxUint64,
		} {
			if j != 0 {
				fmt.Fprintln(&out, ",")
			}
			fmt.Fprintf(&out, "  (%d, %s)", h, p.BlockReward(h).Dec())
		}
		fmt.Fprintln(&out, "]")
	}
	fmt.Fprintln(&out, "\nend Ghost.Emission.Observed")
	if err := os.WriteFile(os.Getenv("GHOST_REWARDS_RECORD"), out.Bytes(), 0600); err != nil {
		t.Fatal(err)
	}
}
