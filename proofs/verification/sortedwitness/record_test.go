// Compile inside the pinned ghosttree package through a Go test overlay.
// Export only layout observations on the synthetic indexed sets.
package ghosttree

import (
	"bytes"
	"fmt"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
)

func TestSortedWitnessRows(t *testing.T) {
	var out strings.Builder
	fmt.Fprintln(&out, "-- Generated from the compiled sorted reader and point reader.")
	fmt.Fprintln(&out, "import SortedOutput\n\nnamespace Ghost.SortedWitness")
	fmt.Fprintln(&out, "\nstructure Observed where")
	fmt.Fprintln(&out, "  set : Nat\n  stride : Nat\n  size : Nat\n  chosen : Bool")
	fmt.Fprintln(&out, "  records : List (Nat × Nat)")
	fmt.Fprintln(&out, "\ndef rows : List Observed := [")
	sep := ""
	for _, set := range IndexedSets {
		emit := func(n int, stride uint64) {
			t.Helper()
			st, s := sortedFixture(t, set, n, stride)
			ws, keys, root, err := SortedWitnessesLimited(st, set, uint64(n))
			if err != nil || len(ws) != n || len(keys) != n || s.root() != root {
				t.Fatalf("%s count or root: %v", set, err)
			}
			positions := make([]uint64, n)
			records := make([]string, n)
			for i, w := range ws {
				key, pos, ok := set.WitnessKey(w)
				if !ok || key != keys[i] || (i > 0 && bytes.Compare(keys[i-1][:], key[:]) >= 0) {
					t.Fatalf("%s record %d order", set, i)
				}
				want, err := s.witness(pos)
				if err != nil || !bytes.Equal(w, want) {
					t.Fatalf("%s record %d point read: %v", set, i, err)
				}
				positions[i] = pos
				var stored uint64
				for level := 0; level < MarkerSetDepth; level++ {
					other := (pos >> level) ^ 1
					h := s.get(s.nodeKey(level, other))
					if h != (common.Hash{}) {
						stored |= 1 << level
					} else {
						h = s.sp.defaultNode(level, other)
					}
					start := s.sp.fieldsSize() + markerIndexSize + 32*level
					if !bytes.Equal(w[start:start+32], h[:]) {
						t.Fatalf("%s record %d level %d", set, i, level)
					}
				}
				records[i] = fmt.Sprintf("(%d, %d)", pos, stored)
			}
			fmt.Fprintf(&out, "%s  ⟨%d, %d, %d, %t, [%s]⟩", sep, uint8(set), stride, len(ws[0]), densePositions(positions), strings.Join(records, ", "))
			sep = ",\n"
		}
		emit(1, 1)
		emit(5, 1)
		if set == CoinLookupSet || set == DataLookupSet {
			emit(5, 2)
			emit(3, 1<<38)
		}
	}
	fmt.Fprintln(&out, "]\n\nend Ghost.SortedWitness")
	if err := os.WriteFile(os.Getenv("GHOST_SORTED_ROWS"), []byte(out.String()), 0600); err != nil {
		t.Fatal(err)
	}
}
