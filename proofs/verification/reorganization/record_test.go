// Exercise the production parent walk, intermediate rewrites and index
// cleanup on an empty in-memory database. Headers and transactions are
// inert labels. No transactions execute and no seals are computed.
package core

import (
	"fmt"
	"math/big"
	"os"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus/ethash"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/trie"
)

type reorgTraceBlock struct {
	block *types.Block
	id    int
	txs   []int
}

func reorgNumbers(ns []int) string {
	out := make([]string, 0, len(ns))
	for _, n := range ns {
		out = append(out, strconv.Itoa(n))
	}
	return "[" + strings.Join(out, ",") + "]"
}

func (x reorgTraceBlock) lean() string {
	return fmt.Sprintf("⟨⟨%d,%d⟩,%s⟩", x.block.NumberU64(), x.id, reorgNumbers(x.txs))
}

func reorgBlocks(xs []reorgTraceBlock) string {
	out := make([]string, 0, len(xs))
	for _, b := range xs {
		out = append(out, b.lean())
	}
	return "[" + strings.Join(out, ",") + "]"
}

type reorgShape struct {
	shared, old, next int
	omit              string
}

func runReorgTrace(t *testing.T, k reorgShape) string {
	t.Helper()
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	bc, err := NewBlockChain(db, &CacheConfig{TrieDirtyDisabled: true}, ghost.InternalNetGenesis(),
		nil, ethash.NewFullFaker(), vm.Config{}, nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer bc.Stop()
	if !bc.chainmu.TryLock() {
		t.Fatal("cannot acquire fresh chain lock")
	}
	defer bc.chainmu.Unlock()
	genesis := reorgTraceBlock{bc.Genesis(), 1, nil}
	ids := map[common.Hash]int{{}: 0, genesis.block.Hash(): 1}
	txids := make(map[int]common.Hash)
	label := func(h common.Hash) int {
		id, ok := ids[h]
		if !ok {
			t.Fatal("unrecognized canonical hash")
		}
		return id
	}
	child := func(parent reorgTraceBlock, id int, keys []int) reorgTraceBlock {
		p := parent.block
		header := &types.Header{Number: new(big.Int).Add(p.Number(), big.NewInt(1)), ParentHash: p.Hash(),
			Difficulty: big.NewInt(1), Root: p.Root(), Time: p.Time() + 1, GasLimit: p.GasLimit(),
			BaseFee: big.NewInt(1), Extra: []byte{byte(id)}}
		ghosttree.GenesisHeaderFields().SetOn(header)
		var txs types.Transactions
		var receipts types.Receipts
		for _, key := range keys {
			tx := types.NewTx(&types.LegacyTx{To: &common.Address{}, Nonce: uint64(key)})
			txs = append(txs, tx)
			txids[key] = tx.Hash()
			receipts = append(receipts, &types.Receipt{Status: 1})
		}
		b := types.NewBlock(header, txs, nil, receipts, trie.NewStackTrie(nil))
		if _, exists := ids[b.Hash()]; exists {
			t.Fatal("duplicate fixture label")
		}
		ids[b.Hash()] = id
		rawdb.WriteBlock(db, b)
		rawdb.WriteReceipts(db, b.Hash(), b.NumberU64(), receipts)
		return reorgTraceBlock{b, id, keys}
	}
	prefix := []reorgTraceBlock{genesis}
	for j := 1; j <= k.shared; j++ {
		prefix = append(prefix, child(prefix[len(prefix)-1], 1+j, []int{j}))
	}
	active := slices.Clone(prefix)
	for j := 1; j <= k.old; j++ {
		active = append(active, child(active[len(active)-1], 20+j, []int{20 + j, 200 + j}))
	}
	for _, b := range active[1:] {
		bc.writeHeadBlock(b.block)
	}
	// Fill the cache from the original branch. Matching transaction
	// hashes may move to different blocks and positions during replacement.
	checkCache := func(b reorgTraceBlock, j, key int) {
		t.Helper()
		loc, tx, err := bc.GetTransactionLookup(txids[key])
		if err != nil || loc == nil || tx == nil || tx.Hash() != txids[key] ||
			loc.BlockHash != b.block.Hash() || loc.BlockIndex != b.block.NumberU64() || loc.Index != uint64(j) {
			t.Fatalf("wrong cached location for transaction %d", key)
		}
	}
	for _, b := range active {
		for j, key := range b.txs {
			checkCache(b, j, key)
		}
	}
	incoming := slices.Clone(prefix)
	for j := 1; j <= k.next; j++ {
		keys := []int{70 + j}
		// Reintroduce both earlier-shared and final-head transactions.
		if j <= k.old {
			keys = append(keys, 200+k.old+1-j)
		}
		incoming = append(incoming, child(incoming[len(incoming)-1], 70+j, keys))
	}
	left, right := slices.Clone(active), slices.Clone(incoming)
	slices.Reverse(left)
	slices.Reverse(right)
	oldHeader, tip := left[0].block.Header(), right[0]
	omit := func(path []reorgTraceBlock, n int) []reorgTraceBlock {
		x := path[n].block
		rawdb.DeleteBody(db, x.Hash(), x.NumberU64())
		bc.blockCache.Remove(x.Hash())
		return path[:n]
	}
	watch := k.shared + max(k.old, k.next) + 4
	extra := "none"
	switch k.omit {
	case "current":
		left = omit(left, 0)
	case "old":
		left = omit(left, 1)
	case "next":
		right = omit(right, 1)
	case "both":
		left = omit(left, 1)
		right = omit(right, 1)
	case "gap":
		high := common.BytesToHash([]byte{0x90})
		ids[high] = 144
		rawdb.WriteCanonicalHash(db, high, uint64(watch-1))
		extra = fmt.Sprintf("some (%d,144)", watch-1)
	case "":
	default:
		t.Fatal("unknown reorganization case")
	}
	probe := common.BytesToHash([]byte{0x12})
	bc.txLookupCache.Add(probe, txLookup{})
	var keys []int
	for key := range txids {
		keys = append(keys, key)
	}
	slices.Sort(keys)
	snapshot := func() string {
		markers := make([]int, watch)
		for n := range markers {
			markers[n] = label(rawdb.ReadCanonicalHash(db, uint64(n)))
		}
		lookups := make([]int, len(keys))
		for i, key := range keys {
			if h := rawdb.ReadTxLookupEntry(db, txids[key]); h != nil {
				lookups[i] = int(*h)
			}
		}
		head := rawdb.ReadHeadBlockHash(db)
		if head != bc.CurrentBlock().Hash() {
			t.Fatal("disk and current head differ")
		}
		return fmt.Sprintf("⟨%d,%s,%s,%t⟩", label(head), reorgNumbers(markers), reorgNumbers(lookups), bc.txLookupCache.Contains(probe))
	}
	err = bc.reorg(oldHeader, tip.block)
	failure := "none"
	switch err {
	case nil:
	case errInvalidOldChain:
		failure = "some .old"
	case errInvalidNewChain:
		failure = "some .replacement"
	default:
		if err.Error() != "current head block missing" {
			t.Fatalf("unexpected error: %v", err)
		}
		failure = "some .current"
	}
	during := snapshot()
	if err == nil {
		bc.writeHeadBlock(tip.block)
	}
	after := snapshot()
	if err == nil {
		if bc.txLookupCache.Len() != 0 {
			t.Fatal("old transaction cache survived branch replacement")
		}
		// Check every indexed transaction in the selected chain against the
		// actual body reader, not just the raw lookup bytes.
		for _, b := range incoming {
			for j, key := range b.txs {
				checkCache(b, j, key)
				checkCache(b, j, key) // Repeat with the new cached entry.
				tx, h, n, index := rawdb.ReadTransaction(db, txids[key])
				if tx == nil || tx.Hash() != txids[key] || h != b.block.Hash() || n != b.block.NumberU64() || index != uint64(j) {
					t.Fatalf("read transaction %d at wrong location", key)
				}
			}
		}
	} else {
		for _, b := range active {
			for j, key := range b.txs {
				if !bc.txLookupCache.Contains(txids[key]) {
					t.Fatalf("cleared transaction %d before completing parent reads", key)
				}
				checkCache(b, j, key)
			}
		}
	}
	return fmt.Sprintf("  ⟨%s,\n   %s, %s,\n   %s, %s, %d, %s,\n   %s, %s, %s⟩",
		reorgBlocks(active), reorgBlocks(left), reorgBlocks(right), tip.lean(), extra, watch, reorgNumbers(keys), failure, during, after)
}

func TestReorganizationProjection(t *testing.T) {
	var rows []string
	for _, k := range []reorgShape{
		{0, 0, 1, ""}, {0, 1, 0, ""}, {1, 2, 0, ""}, {1, 0, 4, ""}, {0, 1, 1, ""},
		{2, 3, 1, ""}, {1, 2, 5, ""}, {2, 3, 3, ""}, {1, 5, 2, ""}, {1, 2, 2, "gap"},
		{0, 1, 2, "current"}, {1, 3, 1, "old"}, {0, 1, 3, "next"},
		{0, 2, 2, "old"}, {1, 2, 2, "next"}, {1, 2, 2, "both"},
	} {
		rows = append(rows, runReorgTrace(t, k))
	}
	h := func(n byte) common.Hash { return common.BytesToHash([]byte{n}) }
	kept := types.HashDifference([]common.Hash{h(3), h(1), h(2), h(1), h(3)}, []common.Hash{h(2), h(2)})
	if !slices.Equal(kept, []common.Hash{h(3), h(1), h(1), h(3)}) {
		t.Fatal("changed transaction deletion order")
	}
	text := "-- Captured from the compiled block and index routines.\nimport ReorgFixtures\n\nnamespace Ghost.Reorganization\n\ndef recorded : List Row := [\n" +
		strings.Join(rows, ",\n") + "]\n\nend Ghost.Reorganization\n"
	if path := os.Getenv("GHOST_REORG_ROWS"); path != "" {
		if err := os.WriteFile(path, []byte(text), 0600); err != nil {
			t.Fatal(err)
		}
	}
	t.Logf("compared %d reorganization cases", len(rows))
}
