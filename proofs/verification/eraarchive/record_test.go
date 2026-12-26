// This file is compiled into cmd/utils by the verification overlay only.
package utils

import (
	"bytes"
	"encoding/json"
	"errors"
	"math"
	"os"
	"path/filepath"
	"testing"
	"time"

	"github.com/ethereum/go-ethereum/core"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/internal/era"
)

type batchSample struct {
	Sizes              []uint64
	Head, Syncs, Bytes uint64
	Pending            int
}

type archiveObservation struct {
	Samples                                              []batchSample
	Count, FileHead, WeightMax, Direct, Replayed, Frozen uint64
	Starts, Widths                                       []uint64
	Restored, Reexported                                 bool
	StopHead, StopSnap, StopSyncs                        uint64
}

func TestArchiveObservation(t *testing.T) {
	var out archiveObservation
	const budget = 8 * 1024 * 1024
	for _, sizes := range [][]uint64{
		{}, {0}, {budget - 1, 0}, {budget - 1, 1}, {budget - 1, 2},
		{budget}, {budget + 1}, {1, math.MaxUint64, 1}, {1, budget, 1}, {budget, budget + 1, 0},
	} {
		t.Run("boundary", func(t *testing.T) {
			chain, db := historyChain(t)
			batch := historyBatch{chain: chain, forker: core.NewForkChoice(chain, nil), start: time.Now()}
			blocks := historyBlocks(chain.Genesis(), len(sizes))
			before := db.syncs.Load()
			for i, n := range sizes {
				if err := batch.add(blocks[i], nil, n); err != nil {
					t.Fatal(err)
				}
			}
			if len(batch.groups) != len(batch.blocks) {
				t.Fatal("misaligned groups")
			}
			out.Samples = append(out.Samples, batchSample{sizes, chain.CurrentSnapBlock().Number.Uint64(),
				db.syncs.Load() - before, batch.size, len(batch.blocks)})
		})
	}

	chain, db := historyChain(t)
	blocks := historyBlocks(chain.Genesis(), 257)
	out.Count = uint64(len(blocks))
	for _, block := range blocks {
		out.WeightMax = max(out.WeightMax, block.Size())
	}
	input := t.TempDir()
	historyArchive(t, input, blocks, chain.Genesis().Difficulty(), nil)
	before := db.syncs.Load()
	if err := ImportHistory(chain, db, input, "unknown"); err != nil {
		t.Fatal(err)
	}
	out.Direct = db.syncs.Load() - before
	out.FileHead = chain.CurrentSnapBlock().Number.Uint64()
	output := t.TempDir()
	if err := ExportHistory(chain, output, 0, math.MaxUint64, 128); err != nil {
		t.Fatal(err)
	}
	files, err := era.ReadDir(output, "unknown")
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range files {
		f, err := os.Open(filepath.Join(output, name))
		if err != nil {
			t.Fatal(err)
		}
		archive, err := era.From(f)
		if err != nil {
			f.Close()
			t.Fatal(err)
		}
		out.Starts = append(out.Starts, archive.Start())
		out.Widths = append(out.Widths, archive.Count())
		if err := f.Close(); err != nil {
			t.Fatal(err)
		}
	}
	replay, rdb := historyChain(t)
	before = rdb.syncs.Load()
	if err := ImportHistory(replay, rdb, output, "unknown"); err != nil {
		t.Fatal(err)
	}
	out.Replayed = rdb.syncs.Load() - before
	out.Frozen, err = rdb.Ancients()
	if err != nil {
		t.Fatal(err)
	}
	out.Restored = true
	for i, b := range blocks {
		n := uint64(i + 1)
		key := b.Hash()
		if rawdb.ReadCanonicalHash(rdb, n) != key ||
			!bytes.Equal(rawdb.ReadHeaderRLP(db, key, n), rawdb.ReadHeaderRLP(rdb, key, n)) ||
			!bytes.Equal(rawdb.ReadBodyRLP(db, key, n), rawdb.ReadBodyRLP(rdb, key, n)) ||
			!bytes.Equal(rawdb.ReadReceiptsRLP(db, key, n), rawdb.ReadReceiptsRLP(rdb, key, n)) ||
			!bytes.Equal(rawdb.ReadTdRLP(db, key, n), rawdb.ReadTdRLP(rdb, key, n)) {
			out.Restored = false
		}
	}
	again := t.TempDir()
	if err := ExportHistory(replay, again, 0, math.MaxUint64, 128); err != nil {
		t.Fatal(err)
	}
	out.Reexported = true
	for _, name := range append(files, "checksums.txt") {
		a, err := os.ReadFile(filepath.Join(output, name))
		if err != nil {
			t.Fatal(err)
		}
		b, err := os.ReadFile(filepath.Join(again, name))
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(a, b) {
			out.Reexported = false
		}
	}
	stopped, sdb := historyChain(t)
	before = sdb.syncs.Load()
	sdb.failAt.Store(before + 2)
	if err := ImportHistory(stopped, sdb, input, "unknown"); !errors.Is(err, errHistorySync) {
		t.Fatalf("sync: %v", err)
	}
	out.StopHead = stopped.CurrentHeader().Number.Uint64()
	out.StopSnap = stopped.CurrentSnapBlock().Number.Uint64()
	out.StopSyncs = sdb.syncs.Load() - before
	data, err := json.Marshal(out)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(os.Getenv("GHOST_ERA_RESULTS"), data, 0600); err != nil {
		t.Fatal(err)
	}
}
