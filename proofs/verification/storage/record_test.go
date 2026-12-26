// Test-only overlay. Record ordinary block-batch writes without changing
// their results, then check the persisted data after a clean close and reopen.
package core

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"math/big"
	"os"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus"
	"github.com/ethereum/go-ethereum/consensus/ethash"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/crypto"
	"github.com/ethereum/go-ethereum/ethdb"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/trie"
	"github.com/ethereum/go-ethereum/triedb"
	"github.com/ethereum/go-ethereum/triedb/pathdb"
	"github.com/syndtr/goleveldb/leveldb"
)

type storageRecord struct {
	key, value []byte
}

type storageProbe struct {
	ethdb.Database
	mu      sync.Mutex
	records [][]storageRecord
}

type storageBatch struct {
	ethdb.Batch
	db      *storageProbe
	entries []storageRecord
}

func (db *storageProbe) NewBatch() ethdb.Batch {
	return &storageBatch{Batch: db.Database.NewBatch(), db: db}
}

func (b *storageBatch) Put(key, value []byte) error {
	if err := b.Batch.Put(key, value); err != nil {
		return err
	}
	b.entries = append(b.entries, storageRecord{bytes.Clone(key), bytes.Clone(value)})
	return nil
}

func (b *storageBatch) Reset() {
	b.Batch.Reset()
	b.entries = nil
}

func (b *storageBatch) Write() error {
	if err := b.Batch.Write(); err != nil {
		return err
	}
	b.db.mu.Lock()
	b.db.records = append(b.db.records, b.entries)
	b.db.mu.Unlock()
	return nil
}

func (db *storageProbe) clearRecords() {
	db.mu.Lock()
	defer db.mu.Unlock()
	db.records = nil
}

func (db *storageProbe) recordCount() int {
	db.mu.Lock()
	defer db.mu.Unlock()
	return len(db.records)
}

func storageOpen(t *testing.T, dir, backend string) *storageProbe {
	t.Helper()
	var d ethdb.Database
	var err error
	switch backend {
	case "level":
		d, err = rawdb.NewLevelDBDatabase(dir, 16, 16, "", false)
	case "pebble":
		d, err = rawdb.NewPebbleDBDatabase(dir, 16, 16, "", false, false)
	}
	if err != nil {
		t.Fatal(err)
	}
	return &storageProbe{Database: d}
}

func storageChain(t *testing.T, db ethdb.Database, mode string) *BlockChain {
	t.Helper()
	cfg := &CacheConfig{
		StateScheme: rawdb.HashScheme, TrieDirtyDisabled: mode == "archive",
		TrieCleanLimit: 1, TrieDirtyLimit: 2, TrieTimeLimit: time.Minute,
	}
	if mode == "path" {
		cfg.StateScheme = rawdb.PathScheme
	}
	genesis := ghost.InternalNetGenesis()
	if len(genesis.Alloc) != 0 {
		t.Fatal("expected empty internal genesis")
	}
	bc, err := NewBlockChain(db, cfg, genesis, nil, ethash.NewFullFaker(), vm.Config{}, nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	return bc
}

var storageAddress = common.Address{0x21}
var storageSlot = common.Hash{0x35}
var storagePreimage = []byte("block storage fixture")
var storagePreimageHash = crypto.Keccak256Hash(storagePreimage)

// This synthetic post-state uses a nonce and a storage slot without any
// balances. No transaction is signed, executed or mined.
func storageFixture(t *testing.T, bc *BlockChain, parent *types.Block, st *state.StateDB) (*types.Block, types.Receipts) {
	t.Helper()
	n := parent.NumberU64() + 1
	st.SetNonce(storageAddress, n)
	st.SetState(storageAddress, storageSlot, ghosttree.Slot(n))
	st.AddPreimage(storagePreimageHash, storagePreimage)
	number := new(big.Int).SetUint64(n)
	root := st.Copy().IntermediateRoot(bc.chainConfig.IsEnabled(bc.chainConfig.GetEIP161dTransition, number))
	h := &types.Header{ParentHash: parent.Hash(), Number: number, Root: root,
		Difficulty: big.NewInt(5), Time: parent.Time() + 1, GasLimit: parent.GasLimit(),
		BaseFee: big.NewInt(1), GasUsed: 21000}
	ghosttree.GenesisHeaderFields().SetOn(h)
	txs := types.Transactions{types.NewTx(&types.LegacyTx{To: &storageAddress, Nonce: n - 1, Gas: 21000})}
	receipts := types.Receipts{{Status: 1, CumulativeGasUsed: 21000, Logs: []*types.Log{{Address: storageAddress, Data: []byte{7}}}}}
	receipts[0].Bloom = types.CreateBloom(receipts)
	block := types.NewBlock(h, txs, nil, receipts, trie.NewStackTrie(nil))
	if st.Error() != nil {
		t.Fatal(st.Error())
	}
	return block, receipts
}

func storageCheckData(t *testing.T, db ethdb.Database, b *types.Block) {
	t.Helper()
	hash, n := b.Hash(), b.NumberU64()
	number := rawdb.ReadHeaderNumber(db, hash)
	block := rawdb.ReadBlock(db, hash, n)
	td := rawdb.ReadTd(db, hash, n)
	parent := rawdb.ReadTd(db, b.ParentHash(), n-1)
	receipts := rawdb.ReadRawReceipts(db, hash, n)
	if number == nil || *number != n || block == nil || block.Hash() != hash ||
		types.DeriveSha(block.Transactions(), trie.NewStackTrie(nil)) != b.TxHash() ||
		td == nil || parent == nil || td.Cmp(new(big.Int).Add(parent, b.Difficulty())) != 0 ||
		len(receipts) != 1 || types.DeriveSha(receipts, trie.NewStackTrie(nil)) != b.ReceiptHash() ||
		!bytes.Equal(rawdb.ReadPreimage(db, storagePreimageHash), storagePreimage) {
		t.Fatal("incomplete block readback")
	}
}

func storageCheckBatch(t *testing.T, db *storageProbe, b *types.Block) string {
	t.Helper()
	db.mu.Lock()
	defer db.mu.Unlock()
	if len(db.records) == 0 || len(db.records[0]) != 6 {
		t.Fatal("expected six writes in the first batch")
	}
	var tags []string
	for _, row := range db.records[0] {
		k := row.key
		switch {
		case len(k) == 42 && k[0] == 'h' && k[41] == 't':
			tags = append(tags, ".td")
		case len(k) == 41 && k[0] == 'b':
			tags = append(tags, ".body")
		case len(k) == 33 && k[0] == 'H' && bytes.Equal(k[1:], b.Hash().Bytes()):
			tags = append(tags, ".number")
		case len(k) == 41 && k[0] == 'h':
			tags = append(tags, ".header")
		case len(k) == 41 && k[0] == 'r':
			tags = append(tags, ".receipts")
		case bytes.Equal(k, append([]byte("secure-key-"), storagePreimageHash.Bytes()...)):
			tags = append(tags, ".preimage")
		default:
			t.Fatal("unexpected batch key")
		}
		if (len(k) == 41 || len(k) == 42) && (binary.BigEndian.Uint64(k[1:9]) != b.NumberU64() || !bytes.Equal(k[9:41], b.Hash().Bytes())) {
			t.Fatal("wrong height or hash")
		}
		if got, err := db.Get(k); err != nil || !bytes.Equal(got, row.value) {
			t.Fatal("batch value differs from database")
		}
	}
	storageCheckData(t, db, b)
	return "[" + strings.Join(tags, ", ") + "]"
}

func storageCheckState(t *testing.T, bc *BlockChain, b *types.Block) bool {
	t.Helper()
	if !bc.HasState(b.Root()) {
		return false
	}
	st, err := bc.StateAt(b.Root())
	if err != nil || st.GetNonce(storageAddress) != b.NumberU64() ||
		st.GetState(storageAddress, storageSlot) != ghosttree.Slot(b.NumberU64()) || st.Error() != nil {
		t.Fatal("incorrect state readback")
	}
	return true
}

func storagePersistent(t *testing.T, backend, mode string, publish bool) string {
	t.Helper()
	dir := t.TempDir()
	db := storageOpen(t, dir, backend)
	bc := storageChain(t, db, mode)
	parent := bc.Genesis()
	st, err := bc.State()
	if err != nil {
		t.Fatal(err)
	}
	b, receipts := storageFixture(t, bc, parent, st)
	ptd := bc.GetTd(parent.Hash(), 0)
	if ptd == nil {
		t.Fatal("missing genesis TD")
	}
	db.clearRecords()
	bc.chainmu.MustLock()
	err = bc.writeBlockWithState(b, receipts, st)
	bc.chainmu.Unlock()
	if err != nil {
		t.Fatal(err)
	}
	tags := storageCheckBatch(t, db, b)
	td := rawdb.ReadTd(db, b.Hash(), 1)
	live := storageCheckState(t, bc, b)
	if !live || bc.CurrentBlock().Hash() != parent.Hash() || rawdb.ReadCanonicalHash(db, 1) != (common.Hash{}) {
		t.Fatal("wrong live state or premature publication")
	}
	queued := bc.triegc.Size()
	disk := "none"
	if mode != "path" {
		disk = fmt.Sprintf("some %t", len(rawdb.ReadLegacyTrieNode(db, b.Root())) > 0)
	}
	if publish {
		bc.chainmu.MustLock()
		bc.writeHeadBlock(b)
		bc.chainmu.Unlock()
	}
	bc.Stop()
	if err := db.Close(); err != nil {
		t.Fatal(err)
	}

	// Reopen a distinct handle on the same directory after clean shutdown.
	db = storageOpen(t, dir, backend)
	storageCheckData(t, db, b)
	bc = storageChain(t, db, mode)
	recovered := storageCheckState(t, bc, b)
	if (bc.CurrentBlock().Hash() == b.Hash()) != publish {
		t.Fatal("unexpected head on reopen")
	}
	bc.Stop()
	if err := db.Close(); err != nil {
		t.Fatal(err)
	}
	return fmt.Sprintf("⟨.%s, .%s, %t, %s, %s, %s, %s, %t, %s, %d, %t⟩",
		backend, mode, publish, ptd, b.Difficulty(), td, tags, live, disk, queued, recovered)
}

// Use a separate, read-only trie for the two ordinary error returns. The
// independent block database is writable. No write is intercepted or failed
// by the recorder and the critical batch-write path is never exercised.
func storageFailure(t *testing.T, which string) string {
	t.Helper()
	db := &storageProbe{Database: rawdb.NewMemoryDatabase()}
	defer db.Close()
	bc := storageChain(t, db, "archive")
	defer bc.Stop()
	parent := bc.Genesis()
	cfg := &triedb.Config{}
	if which == "state" {
		cfg.PathDB = pathdb.ReadOnly
	}
	dir := t.TempDir()
	tmp, err := rawdb.NewLevelDBDatabase(dir, 16, 16, "", false)
	if err != nil {
		t.Fatal(err)
	}
	if err := tmp.Close(); err != nil {
		t.Fatal(err)
	}
	ro, err := rawdb.NewLevelDBDatabase(dir, 16, 16, "", true)
	if err != nil {
		t.Fatal(err)
	}
	defer ro.Close()
	tdb := triedb.NewDatabase(ro, cfg)
	defer tdb.Close()
	st, err := state.New(types.EmptyRootHash, state.NewDatabaseWithNodeDB(ro, tdb), nil)
	if err != nil {
		t.Fatal(err)
	}
	b, receipts := storageFixture(t, bc, parent, st)
	if which == "ancestor" {
		h := b.Header()
		h.ParentHash = common.Hash{0x41}
		b = types.NewBlockWithHeader(h).WithBody(b.Transactions(), nil)
	}
	// Isolate the writer from the chain's live trie, preserving the real
	// header reader, configuration and raw batch implementation.
	writer := &BlockChain{db: db, hc: bc.hc, chainConfig: bc.chainConfig, cacheConfig: bc.cacheConfig, triedb: tdb}
	db.clearRecords()
	err = writer.writeBlockWithState(b, receipts, st)
	if err == nil {
		t.Fatal("expected ordinary write error")
	}
	switch which {
	case "ancestor":
		if !errors.Is(err, consensus.ErrUnknownAncestor) || db.recordCount() != 0 || rawdb.HasBody(db, b.Hash(), 1) {
			t.Fatal("unexpected ancestor error or writes")
		}
	case "state":
		if err.Error() != "read only" {
			t.Fatal(err)
		}
	case "archive":
		if !errors.Is(err, leveldb.ErrReadOnly) {
			t.Fatal(err)
		}
	}
	tags := "[]"
	if which != "ancestor" {
		tags = storageCheckBatch(t, db, b)
	}
	live, stateErr := state.New(b.Root(), state.NewDatabaseWithNodeDB(ro, tdb), nil)
	if stateErr == nil && (live.GetNonce(storageAddress) != 1 || live.GetState(storageAddress, storageSlot) != ghosttree.Slot(1) || live.Error() != nil) {
		t.Fatal("unexpected state after writer error")
	}
	return fmt.Sprintf("(.%s, %s, %t)", which, tags, stateErr == nil)
}

// Follow the cache through the first collection point. Merely preparing
// a side branch leaves the canonical header at height one absent.
func storageRetention(t *testing.T, published, over, pressure bool) string {
	t.Helper()
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	bc := storageChain(t, db, "cached")
	defer bc.Stop()
	bc.chainmu.MustLock()
	defer bc.chainmu.Unlock()
	parent := bc.Genesis()
	var first common.Hash
	for n := uint64(1); n <= TriesInMemory+1; n++ {
		st, err := bc.StateAt(parent.Root())
		if err != nil {
			t.Fatal(err)
		}
		// A normal storage update larger than the 2 MiB dirty cache.
		// The guard at height 128 still defers pressure relief to 129.
		if pressure && n == TriesInMemory {
			for i := uint64(0); i < 16384; i++ {
				st.SetState(storageAddress, ghosttree.Slot(i+1000), ghosttree.Slot(i+1))
			}
		}
		block, receipts := storageFixture(t, bc, parent, st)
		if n == 1 {
			first = block.Root()
		}
		if n == TriesInMemory {
			bc.gcproc = time.Duration(bc.flushInterval.Load())
			if over {
				bc.gcproc++
			}
		}
		if err := bc.writeBlockWithState(block, receipts, st); err != nil {
			t.Fatal(err)
		}
		if published {
			bc.writeHeadBlock(block)
		}
		if n == TriesInMemory {
			_, nodes, _ := bc.triedb.Size()
			if (nodes > 2*1024*1024) != pressure || len(rawdb.ReadLegacyTrieNode(db, first)) != 0 {
				t.Fatalf("unexpected dirty cache size or early write at 128: %v", nodes)
			}
			root, priority := bc.triegc.Peek()
			if root != first || priority != -1 || bc.triegc.Size() != TriesInMemory || bc.lastWrite != 0 {
				t.Fatal("collection before the retention window")
			}
		}
		parent = block
	}
	_, nodes, _ := bc.triedb.Size()
	if pressure && nodes > 2*1024*1024-ethdb.IdealBatchSize {
		t.Fatalf("dirty cache remained above cap: %v", nodes)
	}
	_, priority := bc.triegc.Peek()
	flushed := len(rawdb.ReadLegacyTrieNode(db, first)) != 0
	return fmt.Sprintf("⟨%t, %t, %t, %d, %d, %d, %t, %t⟩", published, over, pressure,
		bc.triegc.Size(), uint64(-priority), bc.lastWrite, bc.gcproc == 0, flushed)
}

func TestStorageProjection(t *testing.T) {
	var disks, failures, cache []string
	for _, backend := range []string{"level", "pebble"} {
		for _, mode := range []string{"archive", "cached", "path"} {
			for _, publish := range []bool{false, true} {
				disks = append(disks, storagePersistent(t, backend, mode, publish))
			}
		}
	}
	for _, which := range []string{"ancestor", "state", "archive"} {
		failures = append(failures, storageFailure(t, which))
	}
	for _, published := range []bool{false, true} {
		for _, over := range []bool{false, true} {
			cache = append(cache, storageRetention(t, published, over, false))
		}
	}
	cache = append(cache, storageRetention(t, false, false, true))
	out := fmt.Sprintf(`-- Generated from the compiled node by record_test.go.
import BlockStorage

namespace Ghost.Storage

inductive Backend where
  | level | pebble
  deriving DecidableEq

structure DiskRow where
  backend : Backend
  mode : Mode
  published : Bool
  parentTD : Nat
  difficulty : Nat
  total : Nat
  batch : List Kind
  live : Bool
  hashNode : Option Bool
  queued : Nat
  reopened : Bool

structure CacheRow where
  published : Bool
  over : Bool
  pressure : Bool
  queued : Nat
  oldest : Nat
  lastWrite : Nat
  reset : Bool
  flushed : Bool
  deriving DecidableEq

def diskRows : List DiskRow :=
  [%s]

def failureRows : List (Failure × List Kind × Bool) :=
  [%s]

def cacheRows : List CacheRow :=
  [%s]

end Ghost.Storage
`, strings.Join(disks, ",\n   "), strings.Join(failures, ",\n   "), strings.Join(cache, ",\n   "))
	if err := os.WriteFile(os.Getenv("GHOST_STORAGE_ROWS"), []byte(out), 0600); err != nil {
		t.Fatal(err)
	}
}
