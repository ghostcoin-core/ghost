package ghostrules

import (
	"bufio"
	"fmt"
	"os"
	"testing"
)

// Observe the actual big integer calculation and every return from
// CheckTimestamp. All cases are synthetic and exercise arithmetic only.
func TestRecordHeaderArithmetic(t *testing.T) {
	f, err := os.Create(os.Getenv("GHOST_HEADER_ARITHMETIC"))
	if err != nil {
		t.Fatal(err)
	}
	out := bufio.NewWriter(f)
	fmt.Fprintln(out, "coefficients", radixBits, polyC1, polyC2, polyC3, polyRound, radix, maxUint256, uint64(maxTimestamp))
	for i, p := range []Params{Launch30s(), Launch60s()} {
		if err := p.Validate(); err != nil {
			t.Fatal(err)
		}
		fmt.Fprintln(out, "profile", i, p.BlockTime, p.HalfLife, p.StartDifficulty, p.MinDifficulty, p.FutureDrift)
		observe := func(g, h, at uint64) {
			steps := p.asert(g, h, at)
			d := p.RequiredDifficulty(g, h, at)
			if h > 0 && steps.difficulty.Cmp(d) != 0 {
				t.Fatal("difficulty")
			}
			fmt.Fprintln(out, "row", i, g, h, at, steps.exponent, steps.shifts, steps.frac, steps.factor, d)
		}
		const limit = ^uint64(0)
		observe(0, 0, 0)
		observe(19, 0, 19)
		observe(0, 1, 0)
		observe(0, 1, limit)
		observe(limit, limit, 0)
		observe(maxTimestamp-1, maxTimestamp-1, maxTimestamp-1)
		observe(0, limit, limit)
		for _, lag := range []int64{-1009 * 3600, -1008 * 3600, -496 * 3600, -256 * 3600,
			-831600, -828000, -3600, 0, 3600, 25200, 28800, 16 * 3600, 256 * 3600} {
			for _, delta := range []int64{-1, 0, 1} {
				observe(1, 150000, uint64(1+150000*int64(p.BlockTime)+lag+delta))
			}
		}
		for _, times := range [][3]uint64{
			{0, 0, 0}, {0, 1, 0}, {0, 30, 0}, {0, 31, 0}, {30, 31, 1},
			{93, 93, 93}, {92, 93, 62}, {92, 93, 63}, {92, 93, 64},
			{maxTimestamp - 2, maxTimestamp - 1, limit}, {maxTimestamp - 1, maxTimestamp, limit},
			{0, maxTimestamp, 0}, {limit, limit, limit}, {0, limit, 0},
		} {
			result := map[error]string{nil: "accept", ErrTimestampOverflow: "overflow",
				ErrTimestampNotAfterParent: "notLater", ErrTimestampTooFarAhead: "future"}[p.CheckTimestamp(times[0], times[1], times[2])]
			if result == "" {
				t.Fatal("timestamp error classification")
			}
			fmt.Fprintln(out, "time", i, times[0], times[1], times[2], result)
		}
	}
	if err := out.Flush(); err != nil {
		t.Fatal(err)
	}
	if err := f.Close(); err != nil {
		t.Fatal(err)
	}
}
