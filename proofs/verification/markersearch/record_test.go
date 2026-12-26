// Test-only overlay. Exercise the two compiled methods on the same
// synthetic point store. markerProbes records every production Has.
package ghosttree

import (
	"errors"
	"fmt"
	"math"
	"os"
	"slices"
	"strings"
	"testing"
)

func TestMarkerProjection(t *testing.T) {
	var rows strings.Builder
	rows.WriteString("import MarkerTrials\n\nnamespace Ghost.MarkerSearch\n\ndef trials : List Trial := [\n")
	list := func(values []uint32) string {
		parts := make([]string, len(values))
		for i, value := range values {
			parts[i] = fmt.Sprint(value)
		}
		return "[" + strings.Join(parts, ",") + "]"
	}
	for i, spec := range []struct {
		depth  int
		filled uint64
		extra  []uint32
		add    uint64
		mode   string
		fault  int64
	}{
		{3, 0, nil, 1, "warm", -1},
		{3, 0, nil, 3, "warm", -1},
		{3, 0, []uint32{3}, 3, "warm", -1},
		{3, 0, []uint32{1, 4, 6}, 1, "warm", -1},
		{3, 1, []uint32{3, 5}, 1, "warm", -1},
		{3, 0, nil, 3, "warm", 3},
		{3, 0, nil, 3, "cold", -1},
		{3, 0, nil, 3, "different", -1},
		{3, 0, []uint32{4, 5, 6}, 2, "terminal", -1},
		{3, 7, nil, 1, "warm", -1},
		{12, 4092, nil, 4, "warm", -1},
		{14, 1023, nil, 2, "warm", -1},
		{32, 0, nil, 3, "warm", 3},
		{32, 0, nil, 3, "cold", 3},
		{32, 1<<31 - 1, nil, 2, "warm", -1},
		{32, math.MaxUint32, nil, 1, "penultimate", -1},
	} {
		occupied := func(pos uint32) bool { return uint64(pos) < spec.filled || slices.Contains(spec.extra, pos) }
		db := &markerProbes{exists: occupied, value: (&stored{number: math.MaxUint64}).encode()}
		h := &History{db: db, p: Params{Depth: spec.depth}}
		var index uint64
		switch spec.mode {
		case "terminal":
			index = math.MaxUint64
		case "penultimate":
			index = math.MaxUint64 - 1
		}
		first, err := h.countAt(DataMarkers, index, math.MaxUint64)
		if err != nil {
			t.Fatal(err)
		}
		old := slices.Clone(db.probes)
		var sent []uint32
		hint := markerHint{index: index, first: first}
		for j := uint64(0); j < spec.add; j++ {
			pos := (first + j) % h.p.capacity()
			if occupied(uint32(pos)) || first+j >= h.p.capacity() && index != math.MaxUint64 {
				t.Fatalf("fixture %d has no such append", i)
			}
			sent = append(sent, uint32(pos))
			hint.end = pos + 1
		}
		if spec.mode == "different" {
			hint.index++
		}
		if spec.mode == "cold" {
			hint = markerHint{}
		}
		db.exists = func(pos uint32) bool { return occupied(pos) || slices.Contains(sent, pos) }
		stop := errors.New("point read failed")
		db.fail = func(pos uint32) error {
			if int64(pos) == spec.fault {
				return stop
			}
			return nil
		}
		db.probes = nil
		expected, expectedErr := h.countAt(DataMarkers, index, math.MaxUint64)
		all := slices.Clone(db.probes)
		db.probes = nil
		got, err := h.markerCount(DataMarkers, index, hint)
		if expected != got || (expectedErr == nil) != (err == nil) ||
			(spec.fault >= 0) != (err != nil) || err != nil && (!errors.Is(err, stop) || !errors.Is(expectedErr, stop)) {
			t.Fatalf("fixture %d: point %d %v, reuse %d %v", i, expected, expectedErr, got, err)
		}
		failure, answer := "none", fmt.Sprintf("some %d", got)
		if spec.fault >= 0 {
			failure, answer = fmt.Sprintf("some %d", spec.fault), "none"
		}
		if i > 0 {
			rows.WriteString(",\n")
		}
		fmt.Fprintf(&rows, "  ⟨%d,%d,%s,%d,.%s,%s,⟨%d,%s,%s,%s,%s⟩⟩",
			spec.depth, spec.filled, list(spec.extra), spec.add, spec.mode, failure,
			first, list(old), answer, list(all), list(db.probes))
	}
	rows.WriteString("\n]\n\nend Ghost.MarkerSearch\n")
	if err := os.WriteFile(os.Getenv("GHOST_MARKER_ROWS"), []byte(rows.String()), 0600); err != nil {
		t.Fatal(err)
	}
}

// Exercise the amortized bounds on prefixes of a single index. Count
// just calls to the marker count method, outside validation and writes.
func TestMarkerSeriesCost(t *testing.T) {
	for _, span := range []struct {
		depth            int
		start, end, step uint64
	}{
		{3, 0, 8, 1},
		{14, 0, 4096, 7},
		{32, 0, 1023, 1},
		{32, 1<<31 - 9, 1<<31 + 9, 1},
		{32, 1<<32 - 19, 1 << 32, 3},
	} {
		db := &markerProbes{value: (&stored{number: 1}).encode()}
		h := &History{db: db, p: Params{Depth: span.depth}}
		var hint markerHint
		var physical, points uint64
		const index = math.MaxUint64 - 1
		for count := span.start; ; {
			db.exists = func(pos uint32) bool { return uint64(pos) < count }
			db.probes = nil
			want, err := h.countAt(CoinMarkers, index, math.MaxUint64)
			if err != nil || want != count {
				t.Fatal(want, err)
			}
			points += uint64(len(db.probes))
			db.probes = nil
			got, err := h.markerCount(CoinMarkers, index, hint)
			if err != nil || got != want {
				t.Fatal(got, err)
			}
			physical += uint64(len(db.probes))
			fuel := uint64(span.depth) + 1
			if physical > count+fuel || physical > count-span.start+2*fuel {
				t.Fatalf("depth %d, from %d through %d, probes %d", span.depth, span.start, count, physical)
			}
			if count == span.end {
				break
			}
			hint = markerHint{index: index, first: count, end: min(span.end, count+span.step)}
			count = hint.end
		}
		t.Logf("depth %d, counts %d through %d, point %d, reuse %d", span.depth, span.start, span.end, points, physical)
	}
}
