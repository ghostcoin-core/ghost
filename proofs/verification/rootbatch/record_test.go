// Compare the selected node's actual root index with a fixed tree of
// headers. The test database is in memory. No blocks are produced.
package ghosttree

import (
	"errors"
	"fmt"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/ethdb"
)

var errStorageStop = errors.New("simulated storage interruption")

type limitedWriter struct {
	target       ethdb.KeyValueWriter
	limit, calls int
}

func (w *limitedWriter) Put(k, v []byte) error {
	if w.calls == w.limit {
		return errStorageStop
	}
	w.calls++
	return w.target.Put(k, v)
}

func (w *limitedWriter) Delete(k []byte) error {
	if w.calls == w.limit {
		return errStorageStop
	}
	w.calls++
	return w.target.Delete(k)
}

func TestPublicationHistory(t *testing.T) {
	must := func(e error) {
		t.Helper()
		if e != nil {
			t.Fatal(e)
		}
	}
	c := newStubChain()
	defer c.db.Close()
	var heads []*types.Header
	// Reuse the same five byte strings across both root namespaces.
	root := func(n int) common.Hash { return testRoot(Coin, n) }
	for i := 0; i < 15; i++ {
		var parent *types.Header
		if i > 0 {
			parent = heads[(i-1)/2]
		}
		heads = append(heads, c.add(parent, root((i*i+i/2+1)%5), root((i+2*i/3+2)%5)))
	}
	kinds := []Kind{Coin, Data}
	read := func(head *types.Header) uint64 {
		n, h, err := c.RootIndexHead()
		must(err)
		if n != head.Number.Uint64() || h != head.Hash() || rawdb.ReadHeadHeaderHash(c.db) != h {
			t.Fatal("published head mismatch")
		}
		var packed uint64
		count := 0
		for _, k := range kinds {
			for i := 0; i < 5; i++ {
				height, present, err := c.RootFirstHeight(k, root(i))
				must(err)
				packed *= 8
				if present {
					if height >= 4 {
						t.Fatal("height outside fixture")
					}
					packed += height + 1
					count++
				}
			}
		}
		if count != len(dumpIndex(t, c.db)) {
			t.Fatal("unexpected key in database")
		}
		return packed
	}
	lookup := func(parent *types.Header) uint64 {
		var packed uint64
		for _, k := range kinds {
			for i := 0; i < 5; i++ {
				yes, err := EligibleRoot(c, parent, k, root(i))
				must(err)
				packed *= 2
				if yes {
					packed++
				}
			}
		}
		return packed
	}
	reset := func(head *types.Header) {
		c.setHead(t, head)
		rawdb.WriteHeadHeaderHash(c.db, head.Hash())
	}
	var log strings.Builder
	fmt.Fprint(&log, "namespace Ghost.RootBatch.Samples\n\n")
	fmt.Fprint(&log, "-- Heights before and after a move and the earlier side-branch eligibility bits.\n")
	fmt.Fprint(&log, "abbrev Row := Nat × Nat × Nat\n\n")
	interruptions := 0
	for i, src := range heads {
		var row []string
		for _, dst := range heads {
			reset(src)
			before := read(src)
			hits := lookup(dst)
			batch := c.db.NewBatch()
			rawdb.WriteHeadHeaderHash(batch, dst.Hash())
			w := &limitedWriter{target: batch, limit: -1}
			must(MoveRootIndex(c.db, c, w, dst))
			if w.calls == 0 || read(src) != before {
				t.Fatal("uncommitted data became visible")
			}
			batch.Reset()
			if read(src) != before {
				t.Fatal("discard changed the index")
			}
			rawdb.WriteHeadHeaderHash(batch, dst.Hash())
			must(MoveRootIndex(c.db, c, batch, dst))
			must(batch.Write())
			after := read(dst)
			row = append(row, fmt.Sprintf("(%d,%d,%d)", before, after, hits))
			// The node invalidates the head in the same batch when staging
			// fails. Exercise each possible count of already staged operations.
			for stop := 0; stop < w.calls; stop++ {
				reset(src)
				batch := c.db.NewBatch()
				rawdb.WriteHeadHeaderHash(batch, dst.Hash())
				short := &limitedWriter{target: batch, limit: stop}
				err := MoveRootIndex(c.db, c, short, dst)
				if !errors.Is(err, errStorageStop) || short.calls != stop {
					t.Fatalf("unexpected boundary %d: %v", stop, err)
				}
				must(rawdb.DeleteGhostRootIndexHead(batch))
				if read(src) != before {
					t.Fatal("early publication")
				}
				must(batch.Write())
				if rawdb.ReadHeadHeaderHash(c.db) != dst.Hash() {
					t.Fatal("target head missing")
				}
				if _, _, err := c.RootIndexHead(); !errors.Is(err, ErrIndexNotReady) {
					t.Fatal("incomplete index reported ready")
				}
				for _, k := range kinds {
					for i := 0; i < 5; i++ {
						yes, err := EligibleRoot(c, dst, k, root(i))
						if yes || !errors.Is(err, ErrIndexNotReady) {
							t.Fatal("unexpected result during invalidation")
						}
					}
				}
				batch = c.db.NewBatch()
				must(MoveRootIndex(c.db, c, batch, dst))
				must(batch.Write())
				if read(dst) != after {
					t.Fatal("rebuild disagrees with incremental move")
				}
				interruptions++
			}
		}
		fmt.Fprintf(&log, "def from%d : List Row := [\n  %s]\n\n", i, strings.Join(row, ",\n  "))
	}
	fmt.Fprintln(&log, "end Ghost.RootBatch.Samples")
	t.Logf("checked %d ordered moves, %d interrupted writer positions", len(heads)*len(heads), interruptions)
	must(os.WriteFile(os.Getenv("GHOST_ROOT_BATCH_RECORD"), []byte(log.String()), 0600))
}
