// Test-only overlay against the unmodified InsertReceiptChain method.
// The live database is empty memory. Every freezer is in a test directory.
package core

import (
	"encoding/binary"
	"errors"
	"fmt"
	"math/big"
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/common/lru"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/ethdb"
	"github.com/ethereum/go-ethereum/internal/syncx"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/rlp"
	"github.com/ethereum/go-ethereum/trie"
)

type receiptScenario struct {
	limit                           uint64
	known                           []uint64
	missing, stop, unlink, blob     uint64
	rewind, snap, reject, undecided uint64
	closed, seeded, extra           bool
	sizes                           []int
	fault                           string
}

func receiptList[T any](xs []T) string {
	parts := make([]string, len(xs))
	for j, x := range xs {
		parts[j] = fmt.Sprint(x)
	}
	return "[" + strings.Join(parts, ",") + "]"
}

func receiptGroup(rs []*types.ReceiptForStorage) string {
	parts := make([]uint64, len(rs))
	for i, r := range rs {
		parts[i] = r.CumulativeGasUsed
	}
	return receiptList(parts)
}

var receiptIO = errors.New("test storage response")
var receiptWrapped = fmt.Errorf("test wrapper: %w", errInsertionInterrupted)

type receiptStore struct {
	ethdb.Database
	cold   *rawdb.Freezer
	t      *testing.T
	cfg    receiptScenario
	bc     *BlockChain
	armed  bool
	id     map[common.Hash]uint64
	events []string
	last   common.Hash
}

func (s *receiptStore) emit(format string, args ...any) {
	if s.armed {
		s.events = append(s.events, fmt.Sprintf(format, args...))
	}
}

func (s *receiptStore) label(hash common.Hash) uint64 {
	n, ok := s.id[hash]
	if !ok {
		s.t.Fatal("unknown fixture hash")
	}
	return n
}

func (s *receiptStore) Ancient(kind string, n uint64) ([]byte, error) { return s.cold.Ancient(kind, n) }
func (s *receiptStore) Ancients() (uint64, error)                     { return s.cold.Ancients() }
func (s *receiptStore) ReadAncients(fn func(ethdb.AncientReaderOp) error) error {
	return s.cold.ReadAncients(fn)
}

func (s *receiptStore) Has(key []byte) (bool, error) {
	ok, err := s.Database.Has(key)
	if s.armed && len(key) == 41 && key[0] == 'b' {
		n := binary.BigEndian.Uint64(key[1:])
		s.emit(".present %d %t", n, ok)
	}
	return ok, err
}

func (s *receiptStore) Put(key, value []byte) error {
	if s.armed {
		if string(key) != "LastFast" || s.bc.CurrentSnapBlock().Hash() != s.last {
			s.t.Fatal("unexpected marker or cache order")
		}
		s.last = common.BytesToHash(value)
		s.emit(".mark %d", s.label(s.last))
	}
	return s.Database.Put(key, value)
}

type receiptFreezer struct {
	ethdb.AncientWriteOp
	s      *receiptStore
	column int
	n      uint64
	group  string
}

func (b *receiptFreezer) AppendRaw(kind string, n uint64, hash []byte) error {
	if b.column != 0 || kind != rawdb.ChainFreezerHashTable || b.s.label(common.BytesToHash(hash)) != n {
		b.s.t.Fatal("unexpected freezer row start")
	}
	b.n, b.column = n, 1
	return b.AncientWriteOp.AppendRaw(kind, n, hash)
}

func (b *receiptFreezer) Append(kind string, n uint64, value any) error {
	order := [...]string{"", "headers", "bodies", "receipts", "diffs"}
	if b.column == 0 || n != b.n || kind != order[b.column] {
		b.s.t.Fatal("freezer table order")
	}
	switch b.column {
	case 1:
		if b.s.label(value.(*types.Header).Hash()) != n {
			b.s.t.Fatal("freezer header")
		}
	case 2:
		txs := value.(*types.Body).Transactions
		if (n == 0 && len(txs) > 0) || (n != 0 && txs[0].Nonce() != n) {
			b.s.t.Fatal("freezer body")
		}
	case 3:
		b.group = receiptGroup(value.([]*types.ReceiptForStorage))
	case 4:
		b.s.emit(".row %d %s %s", n, b.group, value.(*big.Int).String())
	}
	b.column = (b.column + 1) % len(order)
	return b.AncientWriteOp.Append(kind, n, value)
}

func (s *receiptStore) ModifyAncients(fn func(ethdb.AncientWriteOp) error) (int64, error) {
	return s.cold.ModifyAncients(func(op ethdb.AncientWriteOp) error {
		capture := &receiptFreezer{AncientWriteOp: op, s: s}
		if err := fn(capture); err != nil {
			return err
		}
		if capture.column != 0 {
			s.t.Fatal("unfinished row")
		}
		if s.armed && ((s.cfg.fault == "genesis" && capture.n == 0) || (s.cfg.fault == "append" && capture.n != 0)) {
			return receiptIO
		}
		return nil
	})
}

func (s *receiptStore) Sync() error {
	s.emit(".sync")
	switch s.cfg.fault {
	case "sync":
		return receiptIO
	case "coldStop":
		return errInsertionInterrupted
	}
	return s.cold.Sync()
}

func (s *receiptStore) TruncateHead(items uint64) (uint64, error) {
	s.emit(".truncate %d", items)
	if s.cfg.fault == "truncate" {
		return 0, receiptIO
	}
	return s.cold.TruncateHead(items)
}

type receiptBatch struct {
	ethdb.Batch
	s       *receiptStore
	deletes bool
	bytes   int
}

func (s *receiptStore) NewBatch() ethdb.Batch {
	return &receiptBatch{Batch: s.Database.NewBatch(), s: s}
}

func (b *receiptBatch) Put(key, value []byte) error {
	if len(key) != 41 {
		b.s.t.Fatal("unexpected live key")
	}
	n := binary.BigEndian.Uint64(key[1:])
	if b.s.label(common.BytesToHash(key[9:])) != n {
		b.s.t.Fatal("live key pair")
	}
	switch key[0] {
	case 'b':
		var body types.Body
		if err := rlp.DecodeBytes(value, &body); err != nil || len(body.Transactions) == 0 || body.Transactions[0].Nonce() != n {
			b.s.t.Fatal("body readback")
		}
		b.s.emit(".body %d", n)
	case 'r':
		var rs []*types.ReceiptForStorage
		if err := rlp.DecodeBytes(value, &rs); err != nil {
			b.s.t.Fatal(err)
		}
		b.s.emit(".group %d %s", n, receiptGroup(rs))
		if len(b.s.cfg.sizes) != 0 {
			b.bytes += b.s.cfg.sizes[n-1]
		}
		if b.s.cfg.stop == n+1 {
			b.s.bc.StopInsert()
		}
	default:
		b.s.t.Fatal("receipt import staged an unrelated key")
	}
	return b.Batch.Put(key, value)
}

func (b *receiptBatch) Delete(k []byte) error {
	b.deletes = true
	switch {
	case len(k) == 10 && k[0] == 'h' && k[9] == 'n':
		b.s.emit(".drop .canonical %d", binary.BigEndian.Uint64(k[1:]))
	case len(k) == 33 && k[0] == 'H':
		b.s.emit(".drop .number %d", b.s.label(common.BytesToHash(k[1:])))
	case len(k) == 41 || len(k) == 42:
		kind := map[byte]string{'h': "header", 'b': "body", 'r': "receipts"}[k[0]]
		if kind == "" {
			b.s.t.Fatal("cleanup prefix")
		}
		if len(k) == 42 {
			if k[0] != 'h' || k[41] != 't' {
				b.s.t.Fatal("cleanup suffix")
			}
			kind = "td"
		}
		label := b.s.label(common.BytesToHash(k[9:41]))
		if n := binary.BigEndian.Uint64(k[1:]); n != label%50 {
			b.s.t.Fatal("cleanup number")
		}
		b.s.emit(".drop .%s %d", kind, label)
	default:
		b.s.t.Fatalf("unexpected cleanup key %x", k)
	}
	return b.Batch.Delete(k)
}

func (b *receiptBatch) ValueSize() int {
	if len(b.s.cfg.sizes) > 0 && !b.deletes {
		return b.bytes
	}
	return b.Batch.ValueSize()
}

func (b *receiptBatch) Write() error {
	if b.deletes {
		b.s.emit(".clean")
		if b.s.cfg.fault == "cleanup" {
			return receiptIO
		}
	} else {
		b.s.emit(".write %d", b.ValueSize())
		switch b.s.cfg.fault {
		case "tail":
			if b.ValueSize() < ethdb.IdealBatchSize {
				return receiptIO
			}
		case "live":
			return receiptIO
		case "sentinel":
			return errInsertionInterrupted
		case "wrapped":
			return receiptWrapped
		}
	}
	if err := b.Batch.Write(); err != nil {
		return err
	}
	if !b.deletes {
		b.s.emit(".ack")
	}
	return nil
}

func (b *receiptBatch) Reset() {
	b.s.emit(".reset")
	b.bytes = 0
	b.Batch.Reset()
}

// Override only the selector's TD reads for a refusal or unavailable TD.
// The actual block writer reads the fixture's unmodified stored values.
type receiptSelector struct {
	*BlockChain
	cfg receiptScenario
}

func (r receiptSelector) GetTd(hash common.Hash, n uint64) *big.Int {
	if n != 0 && r.cfg.undecided == n {
		return nil
	}
	if n != 0 && r.cfg.reject == n {
		return big.NewInt(1)
	}
	return r.BlockChain.GetTd(hash, n)
}

func (c receiptScenario) input(sizes []int) string {
	fields := []string{fmt.Sprintf("limit := %d", c.limit), "weights := " + receiptList(sizes)}
	for _, item := range []struct {
		name string
		n    uint64
	}{
		{"missing", c.missing}, {"stop", c.stop}, {"unlink", c.unlink}, {"blob", c.blob},
		{"rewind", c.rewind}, {"snap", c.snap}, {"reject", c.reject}, {"undecided", c.undecided},
	} {
		if item.n != 0 {
			fields = append(fields, fmt.Sprintf("%s := %d", item.name, item.n))
		}
	}
	if len(c.known) > 0 {
		fields = append(fields, "known := "+receiptList(c.known))
	}
	if c.closed {
		fields = append(fields, "closed := true")
	}
	if c.seeded {
		fields = append(fields, "seeded := true")
	}
	if c.extra {
		fields = append(fields, "extra := true")
	}
	if c.fault != "" {
		fields = append(fields, "fault := ."+c.fault)
	}
	return "{" + strings.Join(fields, ", ") + "}"
}

func (s *receiptStore) outcome(err error) string {
	switch {
	case err == nil:
		return "none"
	case err == receiptIO:
		return "some (.other 1)"
	case err == receiptWrapped:
		return "some .wrapped"
	case err.Error() == "missing receipts for block at index 2":
		return "some .short"
	case err.Error() == "missing block at index 2":
		return "some .absentBlock"
	case err.Error() == "missing transaction at block index 2, transaction index 1":
		return "some (.absentTx 1)"
	case err.Error() == "missing total difficulty for first ancient block #1":
		return "some .noTotal"
	case err == errSideChainReceipts:
		return "some .side"
	}
	var n, i uint64
	if _, scan := fmt.Sscanf(err.Error(), "containing header #%d", &n); scan == nil {
		return fmt.Sprintf("some (.missing ⟨%d,%d⟩)", n, n)
	}
	if _, scan := fmt.Sscanf(err.Error(), "non contiguous insert: item %d", &i); scan == nil {
		return fmt.Sprintf("some (.discontinuity %d)", i+1)
	}
	if _, scan := fmt.Sscanf(err.Error(), "block #%d contains unexpected blob sidecar in tx at index %d", &n, &i); scan == nil {
		return fmt.Sprintf("some (.sidecar ⟨%d,%d⟩ %d)", n, n, i)
	}
	s.t.Fatalf("unexpected error %v", err)
	return ""
}

func receiptRun(t *testing.T, c receiptScenario) string {
	t.Helper()
	f, err := rawdb.NewChainFreezer(t.TempDir(), "", false)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	s := &receiptStore{Database: rawdb.NewMemoryDatabase(), cold: f, id: make(map[common.Hash]uint64), t: t, cfg: c}
	defer s.Close()
	hc := &HeaderChain{chainDb: s, headerCache: lru.NewCache[common.Hash, *types.Header](16),
		numberCache: lru.NewCache[common.Hash, uint64](16), tdCache: lru.NewCache[common.Hash, *big.Int](16)}
	bc := &BlockChain{hc: hc, chainmu: syncx.NewClosableMutex(), db: s, chainConfig: ghost.InternalNetGenesis().Config,
		blockCache: lru.NewCache[common.Hash, *types.Block](8)}
	s.bc = bc
	bc.forker = NewForkChoice(receiptSelector{bc, c}, nil)
	genesis := types.NewBlock(&types.Header{Number: big.NewInt(0), Difficulty: big.NewInt(10)}, nil, nil, nil, trie.NewStackTrie(nil))
	bc.genesisBlock = genesis
	rawdb.WriteBlock(s, genesis)
	rawdb.WriteTd(s, genesis.Hash(), 0, genesis.Difficulty())
	rawdb.WriteCanonicalHash(s, genesis.Hash(), 0)
	s.id[genesis.Hash()] = 0
	if c.seeded {
		if _, err := rawdb.WriteAncientBlocks(s, types.Blocks{genesis}, []types.Receipts{nil}, genesis.Difficulty()); err != nil {
			t.Fatal(err)
		}
	}
	chain := types.Blocks{genesis}
	var groups []types.Receipts
	var sizes []int
	td := genesis.Difficulty()
	for n := uint64(1); n <= 4; n++ {
		header := &types.Header{ParentHash: chain[n-1].Hash(), Number: new(big.Int).SetUint64(n), Difficulty: new(big.Int).SetUint64(n + 1)}
		if n == c.unlink {
			header.ParentHash = common.Hash{0x22}
		}
		txs := types.Transactions{types.NewTx(&types.LegacyTx{Nonce: n}), types.NewTx(&types.LegacyTx{Nonce: n + 100})}
		if n == c.blob {
			txs[1] = types.NewTx(&types.BlobTx{Nonce: n + 100, Sidecar: &types.BlobTxSidecar{}})
		}
		rs := types.Receipts{{Status: 1, CumulativeGasUsed: n*10 + 1}, {Status: 1, CumulativeGasUsed: n*10 + 2}}
		b := types.NewBlock(header, txs, nil, rs, trie.NewStackTrie(nil))
		chain = append(chain, b)
		groups = append(groups, rs)
		s.id[b.Hash()] = n
		if n != c.missing {
			rawdb.WriteHeader(s, b.Header())
		}
		td = new(big.Int).Add(td, b.Difficulty())
		rawdb.WriteTd(s, b.Hash(), n, td)
		rawdb.WriteCanonicalHash(s, b.Hash(), n)
		if slices.Contains(c.known, n) {
			rawdb.WriteBody(s, b.Hash(), n, b.Body())
			rawdb.WriteReceipts(s, b.Hash(), n, types.Receipts{{Status: 1, CumulativeGasUsed: 999}})
		}
		measure := s.Database.NewBatch()
		rawdb.WriteBody(measure, b.Hash(), n, b.Body())
		rawdb.WriteReceipts(measure, b.Hash(), n, rs)
		sizes = append(sizes, measure.ValueSize())
	}
	if len(c.sizes) > 0 {
		sizes = c.sizes
	}
	// A distinct header at height two exercises deletion of only the
	// noncanonical hash-to-number mapping during ancient cleanup.
	side := chain[2].Header()
	side.Extra = []byte{9}
	s.id[side.Hash()] = 52
	rawdb.WriteHeader(s, side)
	header := chain[4].Header()
	if c.rewind != 0 {
		header = chain[c.rewind].Header()
	}
	hc.SetCurrentHeader(header)
	bc.currentBlock.Store(genesis.Header())
	bc.currentSnapBlock.Store(chain[c.snap].Header())
	s.last = chain[c.snap].Hash()
	rawdb.WriteHeadFastBlockHash(s, s.last)
	if c.closed {
		bc.chainmu.Close()
	}
	if c.stop == 1 {
		bc.StopInsert()
	}
	if c.extra {
		groups = append(groups, types.Receipts{{CumulativeGasUsed: 123}})
	}
	input := slices.Clone(chain[1:])
	switch c.fault {
	case "empty":
		input, groups = nil, nil
	case "short":
		groups = groups[:2]
	case "nilBlock":
		input[2] = nil
	case "nilTx":
		input[2] = types.NewBlockWithHeader(input[2].Header()).WithBody(types.Transactions{input[2].Transactions()[0], nil}, nil)
	case "noTotal":
		rawdb.DeleteTd(s, input[0].Hash(), 1)
	}
	s.armed = true
	index, err := bc.InsertReceiptChain(input, groups, c.limit)
	s.armed = false
	bc.wg.Wait()
	if s.last != bc.CurrentSnapBlock().Hash() || s.last != rawdb.ReadHeadFastBlockHash(s) ||
		bc.CurrentBlock().Hash() != genesis.Hash() || bc.CurrentHeader().Hash() != header.Hash() {
		t.Fatal("unexpected head after import")
	}
	count, e := f.Ancients()
	if e != nil {
		t.Fatal(e)
	}
	// Observe the actual groups left behind even on failure or interruption.
	// When old receipts survive, their single value is deliberately distinct.
	var stored []string
	for i, b := range chain[1:] {
		n := uint64(i + 1)
		var group []uint64
		for _, r := range rawdb.ReadRawReceipts(s, b.Hash(), n) {
			group = append(group, r.CumulativeGasUsed)
		}
		stored = append(stored, receiptList(group))
		h := rawdb.ReadHeaderNumber(s, b.Hash())
		if (n != c.missing && (h == nil || *h != n)) || (n == c.missing && h != nil) {
			t.Fatalf("%+v: unexpected canonical header number mapping for %d", c, n)
		}
	}
	if err == nil && c.fault == "" && c.stop == 0 &&
		(rawdb.ReadHeaderNumber(s, side.Hash()) == nil) != (c.limit >= 2) {
		t.Fatal("side mapping")
	}
	return fmt.Sprintf("  ⟨%s,\n    %d, %s, %d, %d, %s,\n    %s⟩", c.input(sizes), index, s.outcome(err), s.label(s.last), count, receiptList(stored), receiptList(s.events))
}

func TestReceiptImportProjection(t *testing.T) {
	cases := []receiptScenario{
		{}, {limit: 1}, {limit: 2}, {limit: 3}, {limit: 4}, {limit: 9}, {limit: 2, seeded: true},
		{known: []uint64{1, 2}}, {known: []uint64{1, 3, 4}}, {known: []uint64{1, 2, 3, 4}},
		{limit: 2, known: []uint64{3}}, {limit: 2, known: []uint64{4}},
		{missing: 1}, {missing: 3}, {limit: 2, missing: 2}, {limit: 2, missing: 4}, {limit: 1, missing: 4},
		{limit: 2, unlink: 3}, {limit: 1, blob: 3}, {blob: 2, unlink: 2},
		{limit: 2, stop: 1}, {stop: 3}, {stop: 3, sizes: []int{102400, 1, 1, 1}},
		{closed: true}, {limit: 2, closed: true}, {limit: 3, rewind: 1}, {limit: 2, rewind: 3},
		{limit: 3, snap: 1, reject: 3}, {limit: 2, undecided: 2}, {limit: 1, reject: 4}, {undecided: 4},
		{limit: 2, fault: "empty"}, {limit: 2, fault: "short"}, {limit: 2, fault: "nilBlock"},
		{limit: 2, fault: "nilTx"}, {limit: 2, fault: "noTotal"}, {limit: 2, missing: 3},
		{limit: 3, missing: 3}, {limit: 3, missing: 4},
		{limit: 2, fault: "genesis"}, {limit: 2, fault: "append"}, {limit: 2, fault: "sync"},
		{limit: 2, fault: "coldStop"}, {limit: 2, closed: true, fault: "truncate"}, {limit: 2, fault: "cleanup"},
		{fault: "live"}, {fault: "sentinel"}, {fault: "wrapped"}, {limit: 2, fault: "live"},
		{sizes: []int{102399, 1, 102401, 1}}, {sizes: []int{102400, 102400, 102400, 102400}},
		{sizes: []int{102401, 1, 1, 1}, fault: "live"},
		{limit: 2, extra: true}, {limit: 2, missing: 1},
		{limit: 2, known: []uint64{1, 2, 3, 4}}, {limit: 2, snap: 4, reject: 2},
		{stop: 1, missing: 1}, {limit: 2, stop: 1, missing: 2},
		{missing: 2, known: []uint64{1, 2}},
		{missing: 3, sizes: []int{102400, 1, 1, 1}},
		{limit: 1, closed: true, stop: 1}, {closed: true, known: []uint64{1, 2, 3, 4}},
		{sizes: []int{102400, 1, 1, 1}, fault: "tail"},
		{sizes: []int{1, 102400, 1, 1}, fault: "tail", known: []uint64{1, 3}},
	}
	var rows []string
	for _, c := range cases {
		rows = append(rows, receiptRun(t, c))
	}
	text := "-- Generated by the compiled receipt import overlay.\nimport ReceiptImportFixtures\n\nnamespace Ghost.ReceiptImport\n\ndef observations : List Row := [\n" +
		strings.Join(rows, ",\n") + "\n]\n\nend Ghost.ReceiptImport\n"
	if err := os.WriteFile(os.Getenv("GHOST_RECEIPT_IMPORT_ROWS"), []byte(text), 0600); err != nil {
		t.Fatal(err)
	}
	t.Log(len(rows), "receipt import observations")
}
