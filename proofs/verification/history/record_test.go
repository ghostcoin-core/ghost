// This file runs as a test overlay in the pinned node's ghosttree package.
package ghosttree

import (
	"bytes"
	"errors"
	"fmt"
	"maps"
	"math"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/ethdb"
)

// Capture the authoritative head after each successful atomic batch.
// Fail the selected write before forwarding it to the memory database.
type replayDB struct {
	ethdb.Database
	inspect        func(blockID)
	writes, failAt int
	reset          bool
}

type replayBatch struct {
	ethdb.Batch
	db *replayDB
}

func (d *replayDB) NewBatch() ethdb.Batch {
	return &replayBatch{d.Database.NewBatch(), d}
}

func (b *replayBatch) Write() error {
	d := b.db
	d.writes++
	if d.writes == d.failAt {
		return errStoppedWrite
	}
	if err := b.Batch.Write(); err != nil {
		return err
	}
	n, hash, head, err := NewHistory(d).readHead()
	if err != nil {
		return err
	}
	tagged, err := rawdb.ReadGhostTreeTagged(d)
	if err != nil {
		return err
	}
	marked, err := rawdb.ReadGhostTreeMarked(d)
	if err != nil {
		return err
	}
	if head != tagged || head != marked {
		return errors.New("head and index flags disagree")
	}
	if !head {
		d.reset = true
	} else {
		d.inspect(blockID{n, hash})
	}
	return nil
}

type replayCase struct {
	name         string
	a, b, shared int // number of common heights, including genesis
	mode         string
	index        int
	failAt       int
}

// Build a separate store with ApplyBlock, one block at a time, bypassing
// Sync, its branch search and its empty batching. Ignore only abandoned
// block entries, which reset deliberately retains.
func checkReplay(t *testing.T, c *syncChain, id blockID, reset bool) {
	t.Helper()
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	fresh := NewHistory(db)
	for _, b := range c.ancestry(c.blocks[id.hash]) {
		if err := fresh.ApplyBlock(b.hash(), b.header.Number.Uint64(), b.records); err != nil {
			t.Fatal(err)
		}
	}
	if err := writeHead(db, id.number, id.hash); err != nil {
		t.Fatal(err)
	}
	got, want := historyContents(t, c.db), historyContents(t, db)
	for key := range got {
		if _, active := want[key]; reset && !active && strings.HasPrefix(key, "ghost-tree-block-") {
			delete(got, key)
		}
	}
	if !maps.EqualFunc(got, want, bytes.Equal) {
		t.Fatalf("history differs from direct application at %d", id.number)
	}
}

func projectSync(t *testing.T, input replayCase) string {
	t.Helper()
	c := newSyncChain(t)
	defer c.db.Close()
	labels := map[common.Hash]int{c.genesis.hash(): 0}
	grow := func(chain []*testBlock, tip, label int) []*testBlock {
		for len(chain) <= tip {
			count := 0
			if len(chain)%3 == 1 {
				count = 1
			}
			b := c.child(chain[len(chain)-1], byte(label+1), count, count, count, count)
			labels[b.hash()] = label
			chain = append(chain, b)
		}
		return chain
	}
	old := grow([]*testBlock{c.genesis}, input.a, 0)
	shared := append([]*testBlock(nil), old[:input.shared]...)
	if len(shared) == 0 {
		genesis := &testBlock{header: types.CopyHeader(c.genesis.header), st: c.genesis.st}
		genesis.header.Extra = []byte{2}
		c.add(genesis)
		labels[genesis.hash()] = 1
		shared = append(shared, genesis)
	}
	next := grow(shared, input.b, 1)
	target := next[input.b]
	if input.mode != "cold" && input.mode != "coldRecords" {
		c.setHead(old[input.a])
	}
	c.setCanonical(target)
	label := func(id blockID) string {
		b := c.blocks[id.hash]
		if b == nil || b.header.Number.Uint64() != id.number {
			t.Fatalf("unknown block %v", id)
		}
		return fmt.Sprintf("⟨%d,%d⟩", id.number, labels[id.hash])
	}
	missing, unreadable := "none", "none"
	switch input.mode {
	case "missingOld", "missingNew":
		b := old[input.a]
		if input.mode == "missingNew" {
			b = next[input.index]
		}
		id := blockID{b.header.Number.Uint64(), b.hash()}
		missing = "some " + label(id)
		rawdb.DeleteHeader(c.db, id.hash, id.number)
	case "untagged":
		if err := rawdb.DeleteGhostTreeTagged(c.db); err != nil {
			t.Fatal(err)
		}
	case "unmarked", "restart":
		if err := rawdb.DeleteGhostTreeMarked(c.db); err != nil {
			t.Fatal(err)
		}
		if input.mode == "restart" {
			db := &replayDB{Database: c.db, failAt: 2, inspect: func(blockID) { t.Fatal("head published during reset") }}
			if err := NewHistory(db).Sync(target.header, c.records); !errors.Is(err, errStoppedWrite) || !db.reset {
				t.Fatalf("expected interruption after invalidation, got %v", err)
			}
		}
	case "records", "coldRecords":
		unreadable = fmt.Sprintf("some %d", input.index)
	}
	_, _, head, err := NewHistory(c.db).readHead()
	if err != nil {
		t.Fatal(err)
	}
	tagged, err := rawdb.ReadGhostTreeTagged(c.db)
	if err != nil {
		t.Fatal(err)
	}
	marked, err := rawdb.ReadGhostTreeMarked(c.db)
	if err != nil {
		t.Fatal(err)
	}
	if input.mode == "restart" && (head || tagged || marked) {
		t.Fatal("reset left a live head")
	}
	var calls, heads []string
	db := &replayDB{Database: c.db, failAt: input.failAt}
	db.inspect = func(id blockID) {
		heads = append(heads, label(id))
		checkReplay(t, c, id, db.reset)
		// A new reader must find the complete ancestry through each commit.
		h := NewHistory(c.db)
		for _, b := range c.ancestry(c.blocks[id.hash]) {
			data, err := rawdb.ReadGhostTreeBlock(c.db, b.hash())
			if err != nil {
				t.Fatal(err)
			}
			n, slots, err := decodeBlock(data)
			if err != nil || n != b.header.Number.Uint64() || len(slots) != len(b.records) {
				t.Fatalf("incomplete block at %d, error %v", n, err)
			}
			for i, s := range slots {
				r, err := h.read(s)
				if err != nil || r == nil || r.number != n || r.leaf != b.records[i].Leaf || s.kind != b.records[i].Kind {
					t.Fatalf("different record at block %d slot %d", n, i)
				}
			}
		}
	}
	readError := errors.New("record source unavailable")
	err = NewHistory(db).Sync(target.header, func(h *types.Header) ([]Record, error) {
		calls = append(calls, label(blockID{h.Number.Uint64(), h.Hash()}))
		if (input.mode == "records" || input.mode == "coldRecords") && int(h.Number.Uint64()) == input.index {
			return nil, readError
		}
		return c.records(h)
	})
	status := ".ok"
	switch {
	case err == nil:
		c.h = NewHistory(c.db)
		c.checkServed(target)
	case errors.Is(err, errStoppedWrite):
		status = ".write"
	case errors.Is(err, readError):
		status = ".records"
	case strings.HasPrefix(err.Error(), "tree history: header ") && !errors.Is(err, errStaleHistory):
		status = ".header"
	default:
		t.Fatal(err)
	}
	last := "none"
	n, hash, live, err := NewHistory(c.db).readHead()
	if err != nil {
		t.Fatal(err)
	}
	if live {
		last = "some " + label(blockID{n, hash})
		checkReplay(t, c, blockID{n, hash}, db.reset)
	}
	return fmt.Sprintf("  -- %s\n  (⟨%d,%d,%d,⟨%t,%t,%t,true⟩,%s,%s,%d⟩,\n   ⟨%s,[%s],[%s],%t,%s⟩)",
		input.name, input.a, input.b, input.shared, head, tagged, marked, missing, unreadable, input.failAt,
		status, strings.Join(calls, ","), strings.Join(heads, ","), db.reset, last)
}

func projectWalk(t *testing.T) []string {
	t.Helper()
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	const span = 517
	const first uint64 = math.MaxUint64 - span
	ids := make([]blockID, span+1)
	head := &types.Header{Difficulty: big.NewInt(1), BaseFee: big.NewInt(1)}
	for i := range ids {
		head.Number = new(big.Int).SetUint64(first + uint64(i))
		rawdb.WriteHeader(db, head)
		ids[i] = blockID{head.Number.Uint64(), head.Hash()}
		head.ParentHash = ids[i].hash
	}
	var rows []string
	for _, size := range []int{0, 1, 254, 255, 256, 257, 510, 511, 512, 513, span} {
		start := span - size
		var count int
		var last blockID
		err := NewHistory(db).walk(ids[start].number, ids[span], func(b blockID) error {
			if start+count >= len(ids) || ids[start+count] != b {
				t.Fatal("wrong endpoint, order or branch")
			}
			count++
			last = b
			return nil
		})
		if err != nil {
			t.Fatal(err)
		}
		rows = append(rows, fmt.Sprintf("  ⟨%d,%d,%d,%d⟩", ids[start].number, size, count, last.number))
	}
	return rows
}

func TestHistoryProjection(t *testing.T) {
	cases := []replayCase{
		{"fresh", 0, 5, 1, "cold", 0, 0},
		{"unreadable genesis", 0, 3, 1, "coldRecords", 0, 0},
		{"same tip", 5, 5, 6, "", 0, 0},
		{"normal growth", 5, 6, 6, "", 0, 0},
		{"long growth", 1, 8, 2, "", 0, 0},
		{"rewind only", 6, 2, 3, "", 0, 0},
		{"equal heights", 6, 6, 3, "", 0, 0},
		{"shorter replacement", 6, 5, 3, "", 0, 0},
		{"adjacent height on a different branch", 5, 6, 3, "", 0, 0},
		{"taller replacement", 5, 7, 3, "", 0, 0},
		{"different genesis", 2, 3, 0, "", 0, 0},
		{"tag index absent", 4, 4, 5, "untagged", 0, 0},
		{"marker index absent", 4, 4, 5, "unmarked", 0, 0},
		{"interrupted reset", 4, 6, 3, "restart", 0, 0},
		{"missing old link", 5, 4, 3, "missingOld", 0, 0},
		{"missing incoming link", 3, 6, 3, "missingNew", 5, 0},
		{"missing direct parent", 3, 4, 4, "missingOld", 0, 0},
		{"missing single tip", 3, 4, 4, "missingNew", 4, 0},
		{"records after empty blocks", 1, 6, 2, "records", 4, 0},
		{"records after branch switch", 6, 7, 3, "records", 5, 0},
		{"failed parent flush", 1, 6, 2, "records", 4, 1},
		{"failed populated write", 1, 4, 2, "", 0, 2},
		{"failed second revert", 6, 5, 3, "", 0, 2},
	}
	var rows []string
	for _, input := range cases {
		t.Run(input.name, func(t *testing.T) { rows = append(rows, projectSync(t, input)) })
	}
	output := fmt.Sprintf("-- Generated by the compiled History.Sync and walk overlay.\nimport Trials\n\nnamespace Ghost.History\n\ndef observed : List (Trial × Report) := [\n%s\n]\n\ndef walks : List WalkReport := [\n%s\n]\n\nend Ghost.History\n",
		strings.Join(rows, ",\n"), strings.Join(projectWalk(t), ",\n"))
	if err := os.WriteFile(os.Getenv("GHOST_SYNC_ROWS"), []byte(output), 0600); err != nil {
		t.Fatal(err)
	}
}
