// Project public marker operations from the selected node. Rebuild a
// reference order from the input keys independently of the search tree.
package ghosttree

import (
	"bytes"
	"errors"
	"fmt"
	"math/big"
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
)

type expectedLink struct {
	key   common.Hash
	extra uint64
}

func TestRecordedLinks(t *testing.T) {
	st := newState(t)
	var log strings.Builder
	fmt.Fprint(&log, "-- Generated from the selected node's public marker APIs.\nnamespace Ghost.Links\n\n")
	wide := func(bit uint, offset int64) common.Hash {
		n := new(big.Int).Lsh(big.NewInt(1), bit)
		return common.BigToHash(n.Add(n, big.NewInt(offset)))
	}
	inputs := []common.Hash{
		wide(8, 0), wide(256, -1), wide(0, 0), wide(8, -1), wide(128, 0), wide(8, 1),
		wide(128, -1), wide(255, 0), wide(0, 1), wide(255, 1),
	}
	examined := 0
	for _, kind := range []Kind{Coin, Data} {
		sentinelExtra := uint64(0)
		name := "dataRows"
		if kind == Coin {
			sentinelExtra = NoGlobalPosition
			name = "coinRows"
		}
		history := []expectedLink{{common.Hash{}, sentinelExtra}}
		root := func() common.Hash {
			read := DataMarkerRoot
			if kind == Coin {
				read = CoinMarkerRoot
			}
			hash, err := read(st)
			if err != nil {
				t.Fatal(err)
			}
			return hash
		}
		readRows := func() string {
			count := MarkerSetCount
			if kind == Coin {
				count = CoinMarkerSetCount
			}
			if count(st) != uint64(len(history)) {
				t.Fatal("unexpected count")
			}
			order := make([]int, len(history))
			for i := range order {
				order[i] = i
			}
			slices.SortFunc(order, func(i, j int) int { return bytes.Compare(history[i].key[:], history[j].key[:]) })
			next := make([]int, len(history))
			for i, j := range order {
				next[j] = order[(i+1)%len(order)]
			}
			rows := make([]string, len(history))
			for i, want := range history {
				var key, after common.Hash
				var index, extra uint64
				var err error
				if kind == Coin {
					key, after, index, extra, err = CoinMarkerSetLeaf(st, uint64(i))
				} else {
					key, after, index, err = MarkerSetLeaf(st, uint64(i))
				}
				if err != nil || key != want.key || extra != want.extra || index != uint64(next[i]) || after != history[next[i]].key {
					t.Fatalf("unexpected successor, key or extra at %d of %d (%v)", i, len(history), err)
				}
				if (i > 0) != IsSpent(st, kind, key) {
					t.Fatalf("direct marker at %d", i)
				}
				if kind == Coin && i > 0 {
					proof, e := CoinMarkerWitness(st, uint64(i))
					if e != nil || !VerifyCoinMarker(root(), key, extra, proof) {
						t.Fatalf("missing coin inclusion at %d", i)
					}
				}
				rows[i] = fmt.Sprintf("(%s,%s,%d,%d)", key.Big(), after.Big(), index, extra)
				examined++
			}
			return "[" + strings.Join(rows, ", ") + "]"
		}
		if err := MarkSpent(st, kind, 1, common.Hash{}, 0); !errors.Is(err, ErrZeroMarker) {
			t.Fatal("sentinel accepted")
		}
		states := []string{readRows()}
		for n, key := range inputs {
			if IsSpent(st, kind, key) {
				t.Fatal("prematurely spent")
			}
			witness, verify := MarkerAbsenceWitness, VerifyMarkerAbsence
			if kind == Coin {
				witness, verify = CoinMarkerAbsenceWitness, VerifyCoinMarkerAbsence
			}
			proof, err := witness(st, key)
			if err != nil || !verify(root(), key, proof) {
				t.Fatalf("absence before insert %d", n)
			}
			extra := uint64(n)
			if n == 1 {
				extra = MaxGlobalPosition
			}
			if n == 3 {
				extra = NoGlobalPosition
			}
			height := uint64(1 + n/3)
			snap, pre := st.Snapshot(), root()
			mark := func() {
				if err := MarkSpent(st, kind, height, key, extra); err != nil {
					t.Fatal(err)
				}
			}
			mark()
			after := root()
			if verify(after, key, proof) {
				t.Fatal("obsolete absence accepted")
			}
			st.RevertToSnapshot(snap)
			if root() != pre || readRows() != states[n] || IsSpent(st, kind, key) {
				t.Fatal("rollback changed an earlier row")
			}
			mark()
			if kind == Data {
				extra = 0
			}
			history = append(history, expectedLink{key, extra})
			if root() != after {
				t.Fatal("replay changed root")
			}
			states = append(states, readRows())
			if err := MarkSpent(st, kind, height, key, extra); !errors.Is(err, ErrMarkerSpent) || root() != after || readRows() != states[n+1] {
				t.Fatal("second charge changed the index")
			}
		}
		fmt.Fprintf(&log, "def %s : List (List (Nat × Nat × Nat × Nat)) := [\n  %s\n]\n\n", name, strings.Join(states, ",\n  "))
	}
	fmt.Fprintln(&log, "end Ghost.Links")
	if err := os.WriteFile(os.Getenv("GHOST_LINKS_RECORD"), []byte(log.String()), 0600); err != nil {
		t.Fatal(err)
	}
	t.Logf("Checked %d retained rows against direct slots and sorted successors", examined)
}
