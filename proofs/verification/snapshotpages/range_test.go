package rawdb

import (
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"os"
	"strings"
	"testing"
)

// Run the compiled cursor with the pinned scripted iterator. Record answers,
// value fetches and physical releases, including a repeated cleanup call.
func TestOrderedLeafProjection(t *testing.T) {
	stem := []byte{65, 66}
	key := func(n uint32) []byte { return binary.BigEndian.AppendUint32(stem, n) }
	advance, value := errors.New("advance"), errors.New("value")
	word := func(data []byte, err error) string {
		switch err {
		case advance:
			return ".failed 1"
		case value:
			return ".failed 2"
		case nil:
			if data == nil {
				return ".absent"
			}
			if len(data) == 0 {
				return ".found []"
			}
			if len(data) == 1 {
				return fmt.Sprintf(".found [%d]", data[0])
			}
		}
		t.Fatalf("unexpected answer %x, %v", data, err)
		return ""
	}
	var rows []string
	probe := func(i uint32, k, data []byte, early, late error) {
		var event string
		switch {
		case early != nil:
			event = word(nil, early)
		case k == nil:
			event = ".exhausted"
		default:
			// At a wrong width the suffix is never examined.
			var pos uint32
			if len(k) == len(stem)+4 {
				pos = binary.BigEndian.Uint32(k[len(stem):])
			}
			var prefix []string
			for _, b := range k[:min(len(stem), len(k))] {
				prefix = append(prefix, fmt.Sprint(b))
			}
			event = fmt.Sprintf(".key %d [%s] %d (%s)", len(k), strings.Join(prefix, ","), pos, word(data, late))
		}
		it := &leafProbe{key: k, value: data, err: early, valueErr: late}
		r := GhostTreeLeafRange{it: it, prefix: stem}
		b, err := r.Next(i)
		answer := word(b, err)
		r.Release()
		r.Release()
		rows = append(rows, fmt.Sprintf("  ⟨%d,%s,%s,%d,%d⟩", i, event, answer, it.values, it.releases))
	}
	data := []byte{17}
	for _, i := range []uint32{0, 1, 257, 65536, math.MaxUint32} {
		probe(i, key(i), data, nil, nil)
	}
	probe(1, key(0), data, nil, nil)
	probe(1, key(2), data, nil, nil)
	probe(1, binary.BigEndian.AppendUint32([]byte{65, 67}, 1), data, nil, nil)
	probe(1, key(1)[:1], data, nil, nil)
	probe(1, key(1)[:5], data, nil, nil)
	probe(1, append(key(1), 0), data, nil, nil)
	probe(1, nil, data, nil, nil)
	probe(1, key(1), nil, nil, nil)
	probe(1, key(1), []byte{}, nil, nil)
	probe(1, nil, data, advance, nil)
	probe(1, key(1), data, advance, nil)
	probe(1, key(1), data, nil, value)
	probe(1, key(2), data, nil, value)
	const header = "import PageRead\n\nnamespace Ghost.SnapshotPages\n\n" +
		"structure ReadTrial where\n  i : Nat\n  probe : Probe\n  answer : LeafWord\n" +
		"  reads : Nat\n  releases : Nat\n\n" +
		"def readTrials : List ReadTrial := [\n"
	src := header + strings.Join(rows, ",\n") + "]\n\nend Ghost.SnapshotPages\n"
	if err := os.WriteFile(os.Getenv("GHOST_LEAF_ROWS"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
}
