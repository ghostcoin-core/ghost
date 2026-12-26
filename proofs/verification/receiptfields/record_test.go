// A test-only overlay in core. The chain reader is exercised on an isolated
// database without submitting transactions or constructing a valid block.
package core

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"math/big"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/crypto"
	"github.com/ethereum/go-ethereum/ethdb"
	"github.com/ethereum/go-ethereum/ethdb/pebble"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/rlp"
	"github.com/holiman/uint256"
)

func fieldList[T any](xs []T, show func(T) string) string {
	out := make([]string, len(xs))
	for i, x := range xs {
		out[i] = show(x)
	}
	return "[" + strings.Join(out, ",") + "]"
}

func fieldBytes(b []byte) string {
	return fieldList(b, func(v byte) string { return fmt.Sprint(v) })
}

func fieldPayload(l *types.Log) string {
	topics := fieldList(l.Topics, func(x common.Hash) string { return x.Big().String() })
	return fmt.Sprintf("⟨%s,%s,%s⟩", l.Address.Big(), topics, fieldBytes(l.Data))
}

func fieldRLP(t *testing.T, v any) []byte {
	t.Helper()
	out, err := rlp.EncodeToBytes(v)
	if err != nil {
		t.Fatal(err)
	}
	return out
}

// Independent encodings check the exact bytes and field order produced
// by both codecs, including nested address/topics/data lists.
type fieldLog struct {
	Address common.Address
	Topics  []common.Hash
	Data    []byte
}
type fieldStored struct {
	Status []byte
	Total  uint64
	Logs   []fieldLog
}
type fieldCanonical struct {
	Status []byte
	Total  uint64
	Bloom  types.Bloom
	Logs   []fieldLog
}

func storedFields(r *types.Receipt) fieldStored {
	tag := r.PostState
	if len(tag) == 0 && r.Status != types.ReceiptStatusFailed {
		tag = []byte{1}
	}
	s := fieldStored{Status: tag, Total: r.CumulativeGasUsed}
	for _, ev := range r.Logs {
		s.Logs = append(s.Logs, fieldLog{ev.Address, ev.Topics, ev.Data})
	}
	return s
}

func fieldWriteCheck(t *testing.T, db ethdb.Database, b *types.Block, receipts types.Receipts) {
	var want []fieldStored
	for _, r := range receipts {
		want = append(want, storedFields(r))
	}
	encoded := rawdb.ReadReceiptsRLP(db, b.Hash(), b.NumberU64())
	if !bytes.Equal(encoded, fieldRLP(t, want)) {
		t.Fatal("unexpected persisted receipt layout")
	}
}

func canonicalCheck(t *testing.T, r *types.Receipt) {
	s := storedFields(r)
	canonical := fieldCanonical{s.Status, s.Total, r.Bloom, s.Logs}
	want := append([]byte{r.Type}, fieldRLP(t, canonical)...)
	wire, err := r.MarshalBinary()
	if err != nil || !bytes.Equal(wire, want) {
		t.Fatal("canonical receipt mismatch", err)
	}
	var index bytes.Buffer
	types.Receipts{r}.EncodeIndex(0, &index)
	if !bytes.Equal(index.Bytes(), want) {
		t.Fatal("receipt index encoding mismatch")
	}
	if encoded := fieldRLP(t, r); !bytes.Equal(encoded, fieldRLP(t, want)) {
		t.Fatal("typed receipt envelope mismatch")
	}
	var restored types.Receipt
	if err := restored.UnmarshalBinary(want); err != nil {
		t.Fatal(err)
	}
	again, err := restored.MarshalBinary()
	if err != nil || !bytes.Equal(again, want) {
		t.Fatal("round-trip mismatch", err)
	}
}

func fieldTransaction(t *testing.T, kind byte, create bool, nonce uint64) *types.Transaction {
	config := ghost.TestNetGenesis().Config
	addr := common.Address{0x41}
	to := &addr
	if create {
		to = nil
	}
	counted := func(size int) []byte {
		payload := make([]byte, size)
		binary.BigEndian.PutUint16(payload[10:12], 1)
		return payload
	}
	switch kind {
	case types.GhostAccountTxType:
		signer := types.NewGhostAccountSigner(types.LatestSigner(config), common.Hash{0x39})
		tx, err := types.SignGhostAccountTx(signer, ghostBlockKey(23), &types.GhostAccountTx{
			ChainID: config.GetChainID(), Nonce: nonce, GasFeeCap: big.NewInt(20), GasTipCap: big.NewInt(2),
			Gas: 900000, Value: new(big.Int), To: to,
		})
		if err != nil {
			t.Fatal(err)
		}
		return tx
	case types.GhostBindingTxType:
		return types.NewTx(&types.GhostBindingTx{
			ChainID: config.GetChainID(), Nonce: nonce, GasFeeCap: big.NewInt(9), GasTipCap: big.NewInt(8),
			Gas: 900000, Value: new(big.Int), To: to, Scheme: types.GhostScheme(1),
			Binding: types.NewGhostBinding(common.Address{0x52}, common.Hash{0x37}, common.Hash{0x11}),
		})
	case types.GhostRevealTxType:
		return types.NewTx(&types.GhostRevealTx{Payload: make([]byte, types.GhostRevealPayloadSize)})
	case types.GhostDataRevealTxType:
		return types.NewTx(&types.GhostDataRevealTx{Payload: make([]byte, types.GhostDataRevealPayloadSize)})
	case types.GhostPolicyRevealTxType:
		return types.NewTx(&types.GhostPolicyRevealTx{Payload: make([]byte, types.GhostPolicyRevealPayloadSize)})
	case types.GhostPolicyActionTxType:
		return types.NewTx(&types.GhostPolicyActionTx{Payload: make([]byte, types.GhostPolicyActionPayloadSize)})
	case types.GhostBundleTxType:
		return types.NewTx(&types.GhostBundleTx{Payload: counted(types.GhostBundlePayloadSize(1))})
	case types.GhostPublicRootTxType:
		return types.NewTx(&types.GhostPublicRootTx{Payload: counted(types.GhostPublicRootPayloadSize(1))})
	case types.GhostDirectRevealTxType:
		payload := make([]byte, types.GhostDirectRevealPayloadSize)
		binary.BigEndian.PutUint16(payload, types.GhostDirectRevealVersion)
		return types.NewTx(&types.GhostDirectRevealTx{Payload: payload})
	}
	t.Fatal("unsupported fixture")
	return nil
}

func syntheticReceipt(total uint64, count int, marker byte) *types.Receipt {
	// Computed fields are deliberately unrelated so a successful read
	// demonstrates that the storage codec really did discard them.
	r := &types.Receipt{
		Status: types.ReceiptStatusSuccessful, CumulativeGasUsed: total,
		Type: 0x7e, TxHash: common.Hash{0xfe}, BlockHash: common.Hash{0xfd}, TransactionIndex: 99,
		ContractAddress: common.Address{0xfc}, GasUsed: 9191, EffectiveGasPrice: big.NewInt(92),
		BlobGasUsed: 33, BlobGasPrice: big.NewInt(98), Bloom: types.Bloom{1, 2, 3},
	}
	for j := 0; j < count; j++ {
		tag := marker + byte(j)
		ev := &types.Log{Address: common.Address{19: tag}, BlockNumber: 191, BlockHash: common.Hash{0xfa},
			TxHash: common.Hash{0xfd}, TxIndex: 92, Index: 90, Removed: true}
		if j != 1 {
			ev.Topics = []common.Hash{{31: tag}, {31: 7}}
			ev.Data = []byte{tag, 0, 255}
		}
		r.Logs = append(r.Logs, ev)
	}
	return r
}

type fieldFixture struct {
	name                                                             string
	txs                                                              types.Transactions
	rows                                                             types.Receipts
	query                                                            int
	noHeader, nilBase, noBody, noRows, noCanonical, noIndex, noMatch bool
	executed, excessiveBase                                          bool
}

func receiptFixtures(t *testing.T) []fieldFixture {
	call := fieldTransaction(t, 0x52, false, 4)
	create := fieldTransaction(t, 0x52, true, 5)
	bind := fieldTransaction(t, 0x57, false, 7)
	makeBinding := fieldTransaction(t, 0x57, true, 8)
	mixed := fieldFixture{name: "all Ghost codecs", query: 7}
	var total uint64
	for k := byte(0x50); k <= 0x58; k++ {
		tx := fieldTransaction(t, k, k == 0x52 || k == 0x57, uint64(k))
		if k != 0x56 {
			total += tx.Gas()
		}
		r := syntheticReceipt(total, []int{2, 0, 0, 1, 2, 1, 0, 2, 1}[k-0x50], k)
		if k == 0x52 {
			r.Status = types.ReceiptStatusFailed
		}
		mixed.txs = append(mixed.txs, tx)
		mixed.rows = append(mixed.rows, r)
	}
	first := syntheticReceipt(90000, 2, 9)
	second := syntheticReceipt(141000, 1, 11)
	failed := syntheticReceipt(141000, 0, 11)
	failed.Status = types.ReceiptStatusFailed
	root := syntheticReceipt(57, 1, 4)
	root.PostState = bytes.Repeat([]byte{9}, 32)
	bad := syntheticReceipt(100, 1, 8)
	bad.PostState = []byte{2}
	odd := syntheticReceipt(400, 1, 5)
	odd.Status = 7
	return []fieldFixture{
		mixed,
		{name: "executed receipt round trip", executed: true, query: 2},
		{name: "simple calls", txs: types.Transactions{call, bind}, rows: types.Receipts{first, second}, query: 1},
		{name: "creation and failed binding", txs: types.Transactions{create, makeBinding}, rows: types.Receipts{first, failed}, query: 1},
		{name: "missing header", txs: types.Transactions{call}, rows: types.Receipts{first}, noHeader: true},
		{name: "header without fee", txs: types.Transactions{bind}, rows: types.Receipts{first}, nilBase: true},
		{name: "base above cap", txs: types.Transactions{call}, rows: types.Receipts{first}, excessiveBase: true},
		{name: "missing body", txs: types.Transactions{call}, rows: types.Receipts{first}, noBody: true},
		{name: "missing receipts", txs: types.Transactions{call}, noRows: true},
		{name: "empty block"},
		{name: "one fewer receipt", txs: types.Transactions{call, bind}, rows: types.Receipts{first}},
		{name: "one extra receipt", txs: types.Transactions{call}, rows: types.Receipts{first, second}},
		{name: "post-state", txs: types.Transactions{call}, rows: types.Receipts{root}},
		{name: "invalid status bytes", txs: types.Transactions{call, bind}, rows: types.Receipts{first, bad}},
		{name: "nonzero status code", txs: types.Transactions{bind}, rows: types.Receipts{odd}},
		{name: "missing canonical hash", txs: types.Transactions{bind}, rows: types.Receipts{first}, noCanonical: true},
		{name: "missing transaction index", txs: types.Transactions{call}, rows: types.Receipts{first}, noIndex: true},
		{name: "unmatched index entry", txs: types.Transactions{call}, rows: types.Receipts{first}, noMatch: true},
		{name: "repeated transaction hash", txs: types.Transactions{call, call}, rows: types.Receipts{first, second}, query: 1},
		{name: "word boundary", txs: types.Transactions{call, bind}, rows: types.Receipts{syntheticReceipt(math.MaxUint64-4, 0, 0), syntheticReceipt(math.MaxUint64, 1, 4)}},
	}
}
func fieldStoredRows(rows types.Receipts) string {
	return fieldList(rows, func(r *types.Receipt) string {
		return fmt.Sprintf("⟨%s,%d,%s⟩", fieldBytes(storedFields(r).Status), r.CumulativeGasUsed, fieldList(r.Logs, fieldPayload))
	})
}

func fieldRawRows(t *testing.T, rows types.Receipts) string {
	if rows == nil {
		return "none"
	}
	return "some " + fieldList(rows, func(r *types.Receipt) string {
		if r.Type != 0 || r.GasUsed != 0 || r.TxHash != (common.Hash{}) || r.ContractAddress != (common.Address{}) ||
			r.BlockNumber != nil || r.BlockHash != (common.Hash{}) || r.TransactionIndex != 0 || r.EffectiveGasPrice != nil ||
			r.BlobGasUsed != 0 || r.BlobGasPrice != nil || r.Bloom != types.CreateBloom(types.Receipts{r}) {
			t.Fatal("raw metadata or bloom mismatch")
		}
		for _, l := range r.Logs {
			checkBareEvent(t, l)
		}
		return fmt.Sprintf("⟨⟨%d,%s⟩,%d,%s⟩", r.Status, fieldBytes(r.PostState), r.CumulativeGasUsed, fieldList(r.Logs, fieldPayload))
	})
}

func checkBareEvent(t *testing.T, l *types.Log) {
	if l.TxHash != (common.Hash{}) || l.BlockHash != (common.Hash{}) || l.TxIndex != 0 || l.BlockNumber != 0 || l.Index != 0 || l.Removed {
		t.Fatal("unexpected derived metadata on raw event")
	}
}

func receiptObservation(t *testing.T, x fieldFixture, height uint64) string {
	cfg := ghost.TestNetGenesis().Config
	header := &types.Header{Number: new(big.Int).SetUint64(height), Time: 100 + height, Difficulty: big.NewInt(1), GasLimit: 30_000_000, BaseFee: big.NewInt(7)}
	if x.nilBase {
		header.BaseFee = nil
	}
	if x.excessiveBase {
		header.BaseFee = big.NewInt(30)
	}
	if x.executed {
		x.txs, x.rows = executedReceipts(t, header)
	}
	b := types.NewBlockWithHeader(header).WithBody(x.txs, nil)
	blockHash := b.Hash()
	key := common.Hash{0x32}
	if len(x.txs) > 0 && !x.noMatch {
		key = x.txs[x.query].Hash()
	}
	// A compact injective label table keeps the observations independent
	// of transaction byte sizes and of which scheme produced a hash.
	labels := map[common.Hash]int{{}: 0, blockHash: 1, {0x32}: 2}
	for _, tx := range x.txs {
		if _, found := labels[tx.Hash()]; !found {
			labels[tx.Hash()] = len(labels)
		}
	}
	label := func(hash common.Hash) int {
		id, ok := labels[hash]
		if !ok {
			t.Fatal("unknown block or transaction label")
		}
		return id
	}
	sender := func(tx *types.Transaction) (common.Address, int) {
		if tx.Type() == types.GhostAccountTxType {
			a, err := types.GhostAccountAddress(types.MakeSigner(cfg, header.Number, header.Time), tx)
			if err != nil {
				t.Fatal(err)
			}
			return a, 1
		}
		if _, binding, ok := tx.GhostBinding(); ok {
			return binding.Account(), 2
		}
		return common.Address{}, 0
	}
	inputs := fieldList(x.txs, func(tx *types.Transaction) string {
		_, from := sender(tx)
		return fmt.Sprintf("⟨%d,%d,%t,%d,%d,%s,%s⟩", tx.Type(), label(tx.Hash()), tx.To() == nil, from, tx.Nonce(), tx.GasFeeCap(), tx.GasTipCap())
	})
	events := func(logs []*types.Log) string {
		return fieldList(logs, func(l *types.Log) string {
			return fmt.Sprintf("⟨%s,%d,%d,%d,%d,%d,%t⟩", fieldPayload(l), l.BlockNumber, label(l.BlockHash), label(l.TxHash), l.TxIndex, l.Index, l.Removed)
		})
	}
	report := func(r *types.Receipt) string {
		canonicalCheck(t, r)
		if r.BlobGasUsed != 0 || r.BlobGasPrice != nil || r.Bloom != types.CreateBloom(types.Receipts{r}) {
			t.Fatal("derived receipt bloom or blob fields")
		}
		contract := "none"
		if r.ContractAddress != (common.Address{}) {
			tx := x.txs[r.TransactionIndex]
			from, id := sender(tx)
			if id == 0 || crypto.CreateAddress(from, tx.Nonce()) != r.ContractAddress {
				t.Fatal("unexpected creation address")
			}
			contract = fmt.Sprintf("some (%d,%d)", id, tx.Nonce())
		}
		return fmt.Sprintf("⟨%d,%d,%s,%d,%s,%d,%s,%d,⟨%d,%s⟩,%d,%s⟩", r.Type, label(r.TxHash), r.EffectiveGasPrice,
			label(r.BlockHash), r.BlockNumber, r.TransactionIndex, contract, r.GasUsed, r.Status, fieldBytes(r.PostState), r.CumulativeGasUsed, events(r.Logs))
	}
	// Reopen a real database for the mixed block. Small isolated control
	// rows use the same rawdb accessors over the in-memory backend.
	disk := x.executed || len(x.txs) > 4
	dir := filepath.Join(t.TempDir(), "chain")
	open := func() ethdb.Database {
		if !disk {
			return rawdb.NewMemoryDatabase()
		}
		store, err := pebble.New(dir, 16, 16, "", false, false)
		if err != nil {
			t.Fatal(err)
		}
		return rawdb.NewDatabase(store)
	}
	db := open()
	if !x.noHeader {
		rawdb.WriteHeader(db, header)
	}
	if !x.noBody {
		rawdb.WriteBody(db, blockHash, height, b.Body())
	}
	if !x.noRows {
		rawdb.WriteReceipts(db, blockHash, height, x.rows)
	}
	if !x.noCanonical {
		rawdb.WriteCanonicalHash(db, blockHash, height)
	}
	if !x.noIndex {
		rawdb.WriteTxLookupEntries(db, height, []common.Hash{key})
	}
	if disk {
		if err := db.Close(); err != nil {
			t.Fatal(err)
		}
		db = open()
	}
	defer db.Close()
	stored := "none"
	if !x.noRows {
		fieldWriteCheck(t, db, b, x.rows)
		stored = "some " + fieldStoredRows(x.rows)
	}
	if !x.noBody {
		body := rawdb.ReadBody(db, blockHash, height)
		if body == nil || len(body.Transactions) != len(x.txs) {
			t.Fatal("body read failed")
		}
		for i, tx := range body.Transactions {
			if tx.Hash() != x.txs[i].Hash() || tx.Type() != x.txs[i].Type() {
				t.Fatal("transaction order changed")
			}
		}
	}
	base := "none"
	if !x.noHeader {
		base = "some none"
		if header.BaseFee != nil {
			base = fmt.Sprintf("some (some %s)", header.BaseFee)
		}
	}
	raw := rawdb.ReadRawReceipts(db, blockHash, height)
	if raw != nil && len(raw) != len(x.txs) {
		before := rawdb.ReadRawReceipts(db, blockHash, height)
		err := raw.DeriveFields(cfg, blockHash, height, header.Time, header.BaseFee, nil, x.txs)
		if err == nil || err.Error() != "transaction and receipt count mismatch" || !reflect.DeepEqual(before, raw) {
			t.Fatal("count guard must reject before any changes")
		}
	}
	bare := "none"
	if logs := rawdb.ReadLogs(db, blockHash, height); logs != nil {
		bare = "some " + fieldList(logs, func(row []*types.Log) string {
			for _, ev := range row {
				checkBareEvent(t, ev)
			}
			return fieldList(row, fieldPayload)
		})
	}
	full := "none"
	if rows := rawdb.ReadReceipts(db, blockHash, height, header.Time, cfg); rows != nil {
		if x.executed {
			if len(rows) != len(x.rows) {
				t.Fatal("missing processed receipts")
			}
			for i, r := range rows {
				a := x.rows[i]
				if !bytes.Equal(fieldRLP(t, r), fieldRLP(t, a)) || r.TransactionIndex != a.TransactionIndex ||
					r.TxHash != a.TxHash || r.BlockHash != a.BlockHash || r.BlockNumber.Cmp(a.BlockNumber) != 0 ||
					r.ContractAddress != a.ContractAddress || r.GasUsed != a.GasUsed || events(r.Logs) != events(a.Logs) {
					t.Fatalf("receipt %d changed across reopen", i)
				}
			}
		}
		full = "some " + fieldList(rows, report)
	}
	if x.executed && full == "none" {
		t.Fatal("no reconstructed receipts")
	}
	bc := &BlockChain{chainConfig: cfg, db: db}
	live := events(bc.collectLogs(b, false))
	removed := events(bc.collectLogs(b, true))
	queried := "none"
	hit, hash, number, pos := rawdb.ReadReceipt(db, key, cfg)
	if hit != nil {
		if hash != blockHash || height != number || hit.TxHash != key {
			t.Fatal("lookup context mismatch")
		}
		queried = fmt.Sprintf("some (%d,%s)", pos, report(hit))
	} else if hash != (common.Hash{}) || number != 0 || pos != 0 {
		t.Fatal("lookup failure context")
	}
	if !x.noRows {
		fieldWriteCheck(t, db, b, x.rows)
	}
	return fmt.Sprintf("  -- %s\n  (⟨%d,%d,%s,%s,%t,%s,%d,%t,%t⟩,\n   ⟨%s,%s,\n    %s,\n    %s,\n    %s,\n    %s⟩)",
		x.name, label(blockHash), height, base, inputs, !x.noBody, stored, label(key), !x.noIndex, !x.noCanonical,
		fieldRawRows(t, raw), bare, full, live, removed, queried)
}

func TestReceiptFieldReads(t *testing.T) {
	var rows []string
	for i, x := range receiptFixtures(t) {
		t.Run(x.name, func(t *testing.T) { rows = append(rows, receiptObservation(t, x, uint64(i+1))) })
	}
	code := "-- Generated by the compiled receipt readers.\nimport ReceiptTrial\n\nnamespace Ghost.ReceiptFields\n\ndef observed : List (Trial × Report) := [\n" +
		strings.Join(rows, ",\n") + "\n]\n\nend Ghost.ReceiptFields\n"
	if err := os.WriteFile(os.Getenv("GHOST_RECEIPT_ROWS"), []byte(code), 0600); err != nil {
		t.Fatal(err)
	}
}
func TestReceiptFieldCodes(t *testing.T) {
	decode := func(kind byte, payload []byte) string {
		var r types.Receipt
		err := r.UnmarshalBinary(append([]byte{kind}, payload...))
		switch {
		case err == nil:
			if r.Type != kind || r.CumulativeGasUsed != 17 || r.Status != 1 {
				t.Fatal("typed receipt contents changed")
			}
			return ".accepted"
		case err.Error() == "typed receipt too short":
			return ".short"
		case errors.Is(err, types.ErrTxTypeNotSupported):
			return ".unsupported"
		case strings.HasPrefix(err.Error(), "invalid receipt status "):
			return ".invalidStatus"
		case strings.Contains(err.Error(), "too few elements"):
			return ".malformed"
		default:
			t.Fatalf("unexpected result for %#x: %v", kind, err)
		}
		return ""
	}
	var codes, tags []string
	valid := fieldRLP(t, fieldCanonical{Status: []byte{1}, Total: 17})
	invalid := fieldRLP(t, fieldCanonical{Status: []byte{2}, Total: 17})
	for k := 0; k < 128; k++ {
		id := byte(k)
		row := &types.Receipt{Type: id, Status: 1, CumulativeGasUsed: 17}
		var buf bytes.Buffer
		types.Receipts{row}.EncodeIndex(0, &buf)
		full := bytes.Equal(buf.Bytes(), append([]byte{id}, valid...))
		if k == 0 {
			if !bytes.Equal(buf.Bytes(), valid) {
				t.Fatal("legacy encoding")
			}
		} else if !full && !bytes.Equal(buf.Bytes(), []byte{id}) {
			t.Fatal("unexpected index prefix")
		}
		codes = append(codes, fmt.Sprintf("  ⟨%d,%s,%s,%s,%s,%t⟩", k,
			decode(id, nil), decode(id, []byte{0xc0}), decode(id, invalid), decode(id, valid), full))
	}
	for _, tag := range [][]byte{nil, {0}, {1}, {2}, {255}, {0, 1}, bytes.Repeat([]byte{1}, 31), make([]byte, 32), bytes.Repeat([]byte{1}, 32), bytes.Repeat([]byte{1}, 33)} {
		var r types.ReceiptForStorage
		err := rlp.DecodeBytes(fieldRLP(t, fieldStored{Status: tag, Total: 37}), &r)
		outcome := "none"
		if err == nil {
			if r.CumulativeGasUsed != 37 {
				t.Fatal("lost cumulative amount")
			}
			outcome = fmt.Sprintf("some ⟨%d,%s⟩", r.Status, fieldBytes(r.PostState))
		} else if !strings.Contains(err.Error(), "invalid receipt status") {
			t.Fatal(err)
		}
		tags = append(tags, fmt.Sprintf("  (%s,%s)", fieldBytes(tag), outcome))
	}
	code := "-- Generated by the compiled receipt codecs.\nimport ReceiptTrial\n\nnamespace Ghost.ReceiptFields\n\ndef observedCodes : List CodecRow := [\n" +
		strings.Join(codes, ",\n") + "\n]\n\ndef observedTags : List (Bytes × Option Status) := [\n" +
		strings.Join(tags, ",\n") + "\n]\n\nend Ghost.ReceiptFields\n"
	if err := os.WriteFile(os.Getenv("GHOST_RECEIPT_CODES"), []byte(code), 0600); err != nil {
		t.Fatal(err)
	}
}

// A second reopen case uses receipts produced by the real application
// path. A reverted LOG between two successful calls must leave no gap in
// the two retained log indices.
func executedReceipts(t *testing.T, header *types.Header) (types.Transactions, types.Receipts) {
	cfg := ghost.TestNetGenesis().Config
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	st, err := state.New(types.EmptyRootHash, state.NewDatabase(db), nil)
	if err != nil {
		t.Fatal(err)
	}
	logAddr := common.Address{18: 1, 19: 43}
	revertAddr := common.Address{18: 1, 19: 44}
	push := byte(vm.PUSH1)
	code := []byte{push, 7, push, 0, push, 0, byte(vm.LOG1)}
	st.SetCode(logAddr, append(code, byte(vm.STOP)))
	st.SetCode(revertAddr, append(code, push, 0, push, 0, byte(vm.REVERT)))
	signer := types.NewGhostAccountSigner(types.LatestSigner(cfg), common.Hash{0x39})
	var txs types.Transactions
	var rows types.Receipts
	var used uint64
	gas := new(GasPool).AddGas(header.GasLimit)
	context := NewEVMBlockContext(header, nil, &common.Address{0x88})
	evm := vm.NewEVM(context, vm.TxContext{}, st, cfg, vm.Config{})
	for i, to := range []*common.Address{&logAddr, &revertAddr, &logAddr, nil} {
		tx, err := types.SignGhostAccountTx(signer, ghostBlockKey(23), &types.GhostAccountTx{
			ChainID: cfg.GetChainID(), Nonce: uint64(i), GasFeeCap: big.NewInt(20), GasTipCap: big.NewInt(2),
			Gas: 900000, Value: new(big.Int), To: to,
		})
		if err != nil {
			t.Fatal(err)
		}
		msg, err := TransactionToMessage(tx, signer, header.BaseFee)
		if err != nil {
			t.Fatal(err)
		}
		if i == 0 {
			st.SetBalance(msg.From, uint256.NewInt(1_000_000_000))
		}
		st.SetTxContext(tx.Hash(), i)
		r, err := applyTransaction(msg, cfg, gas, st, header.Number, header.Hash(), tx, &used, evm)
		if err != nil {
			t.Fatal(err)
		}
		if (r.Status == types.ReceiptStatusFailed) != (i == 1) || len(r.Logs) != []int{1, 0, 1, 0}[i] {
			t.Fatalf("unexpected execution at %d", i)
		}
		txs = append(txs, tx)
		rows = append(rows, r)
	}
	if used+gas.Gas() != header.GasLimit {
		t.Fatal("inconsistent block gas fixture")
	}
	return txs, rows
}
