// Overlay on the selected ghosttree package. Reconstruct the predecessor
// and split from the set of emitted leaves, independently of its search.
package ghosttree

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"maps"
	"math/bits"
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
)

func TestOrderedSearch(t *testing.T) {
	number := func(x uint64) (v common.Hash) {
		binary.BigEndian.PutUint64(v[24:], x)
		return
	}
	for _, set := range IndexedSets {
		spec, err := set.spec()
		if err != nil {
			t.Fatal(err)
		}
		st := newState(t)
		leaves := map[uint64]common.Hash{0: {}}
		refs := map[common.Hash]common.Hash{}
		root := K(spec.slotTag, []byte{3})
		edge := func(id uint64, field byte) common.Hash {
			v := number(id)
			return K(spec.slotTag, []byte{4}, v[27:], []byte{field})
		}
		directions := [2]int{}
		for i := 1; i <= 120; i++ {
			at := uint64(i)
			key := common.Hash{byte(1 + (i*137)%251)}
			var extra uint64
			switch spec.layout {
			case layoutLookup:
				if i > 60 {
					at += 1 << 39
				}
				// Repeat tags at non-adjacent, sparse positions.
				key = lookupKey(LookupTag{1 + key[0]%31}, at-1)
			case layoutCoinMarker:
				extra = uint64(2048 + i)
			}
			var prior uint64
			split := -1
			for pos, old := range leaves {
				under := leaves[prior]
				if bytes.Compare(old[:], key[:]) < 0 && bytes.Compare(old[:], under[:]) > 0 {
					prior = pos
				}
				for j := range key {
					if diff := key[j] ^ old[j]; diff != 0 {
						split = max(split, 8*j+bits.LeadingZeros8(diff))
						break
					}
				}
			}
			if split < 0 {
				t.Fatal("missing split")
			}
			bit := func(i int) byte { return key[i/8] >> (7 - i%8) & 1 }
			dir := bit(split)
			directions[dir]++
			point := root
			for {
				ref := refs[point]
				p := binary.BigEndian.Uint64(ref[24:])
				if p&1 == 0 {
					break
				}
				level := refs[edge(p>>1, 0)]
				b := int(level[31])
				if b >= split {
					break
				}
				point = edge(p>>1, 1+bit(b))
			}
			search := newISet(spec, st)
			limit, err := search.limit()
			if err != nil {
				t.Fatal(err)
			}
			low, apply, err := search.lowLeaf(key, limit, at)
			if low != prior || err != nil || apply == nil || len(search.order) != 0 {
				t.Fatalf("%s step %d candidate %d, want %d, err %v", set, i, low, prior, err)
			}
			// The complete callback includes the unchanged displaced reference.
			keys := []common.Hash{edge(at, 0), edge(at, 1+dir), edge(at, 2-dir), point}
			values := []common.Hash{number(uint64(split)), number(2 * at), refs[point], number(2*at + 1)}
			expected := map[common.Hash]common.Hash{}
			for j, k := range keys {
				expected[k], refs[k] = values[j], values[j]
			}
			apply()
			if !slices.Equal(search.order, keys) || !maps.Equal(search.writes, expected) {
				t.Fatalf("%s step %d mismatch in ordered callback", set, i)
			}
			check := func(stage string) {
				view := newISet(spec, st)
				got, err := view.below(key)
				if err != nil || got != prior || len(view.order) != 0 {
					t.Fatalf("%s step %d %s got %d want %d, err %v", set, i, stage, got, prior, err)
				}
			}
			check("missing")
			plan := newISet(spec, st)
			if err := plan.plan(key, extra, at); err != nil {
				t.Fatal(err)
			}
			if len(plan.order) < 4 || !slices.Equal(plan.order[len(plan.order)-4:], keys) {
				t.Fatalf("%s step %d callback position", set, i)
			}
			plan.commit()
			leaves[at] = key
			for k, v := range expected {
				if st.GetState(spec.account(), k) != v {
					t.Fatalf("%s step %d committed reference", set, i)
				}
			}
			check("present")
			again := newISet(spec, st)
			limit, err = again.limit()
			if err != nil {
				t.Fatal(err)
			}
			if _, retry, err := again.lowLeaf(key, limit, 0); err != ErrMarkerSpent || retry != nil || len(again.order) != 0 {
				t.Fatalf("%s step %d duplicate result %v", set, i, err)
			}
		}
		if directions[0]*directions[1] == 0 {
			t.Fatalf("%s missing direction", set)
		}
		t.Logf("%s passed 120 full inserts and before/after queries, directions %v", set, directions)
	}
}

// Make a path with all 256 distinct critical bits. Both walks must
// reach the last leaf at the exact loop bound.
func TestOrderedDepth(t *testing.T) {
	for _, kind := range []Kind{Coin, Data} {
		for _, rising := range []bool{false, true} {
			st := newState(t)
			spec := markerSpec(kind)
			var key common.Hash
			for bit := 0; bit < 256; bit++ {
				if !rising {
					key = common.Hash{}
				}
				key[bit/8] |= 0x80 >> (bit % 8)
				plan := newISet(spec, st)
				if err := plan.plan(key, uint64(bit), uint64(bit+1)); err != nil {
					t.Fatal(err)
				}
				plan.commit()
			}
			s := newISet(spec, st)
			want, largest := uint64(0), uint64(1)
			if rising {
				want, largest = 255, 256
			}
			if got, err := s.below(key); err != nil || got != want {
				t.Fatalf("depth 256: got %d err %v", got, err)
			}
			ref, err := s.uint(s.indexRootKey(), "root")
			if err != nil {
				t.Fatal(err)
			}
			if got, err := s.maxLeaf(ref, 257); err != nil || got != largest {
				t.Fatalf("max: got %d err %v", got, err)
			}
		}
	}

}

// Record the live word layout and the returned lower position, split,
// pointer and displaced word for direct kernel reduction.
func TestOrderedRows(t *testing.T) {
	st := newState(t)
	for i, x := range []byte{0x20, 0x50, 0x28, 0x51} {
		plan := newMarkerSet(st)
		if err := plan.plan(common.Hash{x}, 0, uint64(i+1)); err != nil {
			t.Fatal(err)
		}
		plan.commit()
	}
	view := newMarkerSet(st)
	limit, err := view.limit()
	if err != nil || limit != 5 {
		t.Fatalf("count %d err %v", limit, err)
	}
	integer := func(key common.Hash) uint64 {
		v, err := view.uint(key, "search word")
		if err != nil {
			t.Fatal(err)
		}
		return v
	}
	var out strings.Builder
	fmt.Fprint(&out, "-- Projected from the selected node's in-memory ordered search.\nimport SearchNext\n\nnamespace Ghost.Writes.Search\n\n")
	fmt.Fprintf(&out, "def observedLimit : Nat := %d\n\ndef observed : Read\n  | .indexRoot => %d\n", limit, integer(view.indexRootKey()))
	pointers := map[common.Hash]string{view.indexRootKey(): ".indexRoot"}
	for id := uint64(0); id < limit; id++ {
		key := view.get(view.leafKey(id, 0))
		if key != (common.Hash{key[0]}) {
			t.Fatal("unexpected leaf suffix")
		}
		fmt.Fprintf(&out, "  | .leaf %d 0 => %d <<< 248\n", id, key[0])
		if id == 0 {
			continue
		}
		for f := byte(0); f <= 2; f++ {
			k := view.indexNodeKey(id, f)
			c := fmt.Sprintf(".branch %d %d", id, f)
			if f != 0 {
				pointers[k] = c
			}
			fmt.Fprintf(&out, "  | %s => %d\n", c, integer(k))
		}
	}
	fmt.Fprint(&out, "  | _ => 0\n\ndef observedCases : List (Nat × Nat × Option Prepared) := [\n")
	var trials []string
	for _, x := range []byte{1, 0x10, 0x20, 0x21, 0x28, 0x30, 0x40, 0x50, 0x51, 0x52, 0x60, 0xff} {
		query := common.Hash{x}
		before, err := view.below(query)
		if err != nil {
			t.Fatal(err)
		}
		s := newMarkerSet(st)
		low, apply, err := s.lowLeaf(query, limit, limit)
		payload := "none"
		if err != ErrMarkerSpent {
			if err != nil || apply == nil || low != before {
				t.Fatalf("query %d: %v", x, err)
			}
			apply()
			if len(s.order) != 4 {
				t.Fatalf("query %d: %d writes", x, len(s.order))
			}
			pointer := s.order[3]
			if _, ok := pointers[pointer]; !ok {
				t.Fatal("unknown reference")
			}
			bit := s.writes[s.order[0]]
			payload = fmt.Sprintf("some ⟨%d,%d,%s,%d⟩", low, binary.BigEndian.Uint64(bit[24:]), pointers[pointer], integer(pointer))
		}
		trials = append(trials, fmt.Sprintf("  (%d <<< 248, %d, %s)", x, before, payload))
	}
	fmt.Fprint(&out, strings.Join(trials, ",\n"), "]\n\nend Ghost.Writes.Search\n")
	if err := os.WriteFile(os.Getenv("GHOST_SEARCH_ROWS"), []byte(out.String()), 0600); err != nil {
		t.Fatal(err)
	}
}
