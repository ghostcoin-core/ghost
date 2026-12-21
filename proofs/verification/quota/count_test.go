package ghosttree

import (
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"testing"

	"github.com/ethereum/go-ethereum/ethdb"
)

// Exercise the real search and record decoder without allocating a full tree.
// A position below the boundary has been written by the selected anchor.
// The remaining positions are either absent or present only at a later height.
type virtualLeaves struct {
	ethdb.Database
	t                     *testing.T
	kind                  Kind
	boundary, height      uint64
	future                bool
	probes, fetches, fail int
}

func (v *virtualLeaves) position(key []byte) uint64 {
	n := len(key)
	if n < 13 || key[n-13] != byte(v.kind) || binary.BigEndian.Uint64(key[n-12:]) != 0 {
		v.t.Fatal("unexpected tree lookup")
	}
	return uint64(binary.BigEndian.Uint32(key[n-4:]))
}

var stopRead = errors.New("reader stopped")

func (v *virtualLeaves) Has(key []byte) (bool, error) {
	i := v.position(key)
	v.probes++
	if v.probes == v.fail {
		return false, stopRead
	}
	return i < v.boundary || v.future, nil
}

func (v *virtualLeaves) Get(key []byte) ([]byte, error) {
	i := v.position(key)
	v.fetches++
	record := stored{number: v.height}
	if i >= v.boundary {
		if !v.future || v.height == math.MaxUint64 {
			v.t.Fatal("read a missing record")
		}
		record.number++
	}
	return record.encode(), nil
}

func TestAnchorBounds(t *testing.T) {
	dir := os.Getenv("GHOST_COUNT_RECORD")
	if dir == "" {
		t.Fatal("missing record directory")
	}
	out, err := os.Create(filepath.Join(dir, "CountRows.lean"))
	if err != nil {
		t.Fatal(err)
	}
	fmt.Fprintln(out, "-- Measured by the real history count loop.\nnamespace Ghost.Quota")
	fmt.Fprintln(out, "\nstructure CountCase where\n  boundary : Nat\n  probes : Nat\n  found : Nat\n  fetchedWhenAbsent : Nat\n  fetchedWhenLater : Nat")
	fmt.Fprintln(out, "\ndef measured : List CountCase := [")
	top := Release.capacity()
	if top != 1<<32 {
		t.Fatalf("unexpected production capacity %d", top)
	}
	widths := []uint64{0, 1, 2, 10, 10240, 11184128, top/2 - 1, top / 2, top/2 + 1, top - 1, top}
	for j, k := range widths {
		var probes, absent, later int
		for _, kind := range []Kind{Coin, Data, CoinMarkers, DataMarkers} {
			for _, height := range []uint64{0, 1, 5256000, 1<<32 + 317, math.MaxUint64 - 1, math.MaxUint64} {
				for _, future := range []bool{false, true} {
					if height == math.MaxUint64 && future {
						continue
					}
					db := &virtualLeaves{t: t, kind: kind, boundary: k, height: height, future: future}
					count, err := NewHistory(db).countAt(kind, 0, height)
					if err != nil || count != k || db.probes > 33 || db.probes < 32 || db.fetches > db.probes {
						t.Fatalf("boundary %d at %d: %d probes, %d reads, count %d, error %v", k, height, db.probes, db.fetches, count, err)
					}
					if probes == 0 {
						probes = db.probes
						absent = db.fetches
						later = probes
					}
					if db.probes != probes || (!future && db.fetches != absent) || (future && db.fetches != later) {
						t.Fatal("changed lookup sequence")
					}
				}
			}
		}
		if j != 0 {
			fmt.Fprintln(out, ",")
		}
		fmt.Fprintf(out, "  ⟨%d,%d,%d,%d,%d⟩", k, probes, k, absent, later)
	}
	fmt.Fprintln(out, "]\n\nend Ghost.Quota")
	if err := out.Close(); err != nil {
		t.Fatal(err)
	}
	for failure := 1; failure <= 33; failure++ {
		db := &virtualLeaves{t: t, kind: Coin, fail: failure}
		if _, err := NewHistory(db).countAt(Coin, 0, 0); !errors.Is(err, stopRead) || db.probes != failure {
			t.Fatal("count error ignored")
		}
	}
}
