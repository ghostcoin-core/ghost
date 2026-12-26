// Test-only Go overlay. All blocks and stores are local synthetic fixtures.
package core

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"math/big"
	"os"
	"os/exec"
	"strconv"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/common/lru"
	"github.com/ethereum/go-ethereum/consensus/ethash"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/ethdb"
	"github.com/ethereum/go-ethereum/internal/syncx"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/rlp"
	"github.com/ethereum/go-ethereum/trie"
)

type headProbe struct {
	ethdb.Database
	t                         *testing.T
	chain                     *BlockChain
	old, next                 *types.Block
	armed, started            bool
	fail                      string
	markers                   []string
	roots                     int
	invalidated, acknowledged bool
	phases                    []string
}

type headBatch struct {
	ethdb.Batch
	db *headProbe
}

func (p *headProbe) NewBatch() ethdb.Batch {
	b := p.Database.NewBatch()
	if p.armed && !p.started {
		p.started = true
		return &headBatch{b, p}
	}
	return b
}

func (p *headProbe) id(h common.Hash) int {
	if h == (common.Hash{}) {
		return 0
	}
	if h == p.old.Hash() {
		return 2
	}
	if h == p.next.Hash() {
		return 1
	}
	p.t.Fatalf("unexpected block hash %x", h)
	return -1
}

func (p *headProbe) observe() {
	bc := p.chain
	p.phases = append(p.phases, fmt.Sprintf("⟨[%d,%d,%d,%d], [%d,%d,%d,%d,%d,%d]⟩",
		p.id(rawdb.ReadHeadHeaderHash(p)), p.id(rawdb.ReadHeadFastBlockHash(p)),
		p.id(rawdb.ReadHeadBlockHash(p)), p.id(bc.GetCanonicalHash(p.next.NumberU64())),
		p.id(bc.CurrentHeader().Hash()), p.id(bc.hc.currentHeaderHash),
		p.id(bc.CurrentSnapBlock().Hash()), p.id(bc.CurrentBlock().Hash()),
		p.id(bc.CurrentSafeBlock().Hash()), p.id(bc.CurrentFinalBlock().Hash())))
}

var headFault = errors.New("synthetic batch error")

func (p *headProbe) stopAt(site string) error {
	if p.fail != site {
		return nil
	}
	if p.chain.CurrentBlock().Hash() != p.old.Hash() || p.chain.CurrentSnapBlock().Hash() != p.old.Hash() ||
		p.chain.CurrentHeader().Hash() != p.old.Hash() || p.chain.hc.currentHeaderHash != p.old.Hash() ||
		rawdb.ReadHeadBlockHash(p) != p.old.Hash() || p.acknowledged {
		p.t.Fatal("head advanced before the failing operation")
	}
	fmt.Println("head test reached", site)
	return headFault
}

func (b *headBatch) Put(key, value []byte) error {
	p, n, h := b.db, b.db.next.NumberU64(), b.db.next.Hash()
	var tag string
	want := h[:]
	switch {
	case string(key) == "LastHeader":
		tag = ".header"
	case string(key) == "LastFast":
		tag = ".snap"
	case string(key) == "LastBlock":
		tag = ".block"
	case bytes.Equal(key, append(binary.BigEndian.AppendUint64([]byte("h"), n), 'n')):
		tag = fmt.Sprintf(".canonical %d", n)
	case len(key) == 33 && key[0] == 'l':
		for _, tx := range p.next.Transactions() {
			if bytes.Equal(key[1:], tx.Hash().Bytes()) {
				tag = fmt.Sprintf(".tx %d", tx.Nonce())
				break
			}
		}
		if tag == "" {
			p.t.Fatalf("unknown transaction key %x", key)
		}
		want = new(big.Int).SetUint64(n).Bytes()
	case bytes.HasPrefix(key, []byte("ghost-root-")):
		p.roots++
		return b.Batch.Put(key, value)
	case string(key) == "GhostRootIndexHead":
		if p.fail == "root" || p.fail == "delete" {
			return headFault
		}
		if !bytes.Equal(value, append(binary.BigEndian.AppendUint64(nil, n), h[:]...)) {
			p.t.Fatal("unexpected root head")
		}
		return b.Batch.Put(key, value)
	default:
		p.t.Fatalf("unexpected key %x", key)
	}
	if !bytes.Equal(want, value) {
		p.t.Fatalf("unexpected value %x for %x", value, key)
	}
	if err := p.stopAt(fmt.Sprintf("put%d", len(p.markers))); err != nil {
		return err
	}
	p.markers = append(p.markers, tag)
	return b.Batch.Put(key, value)
}

func (b *headBatch) Delete(key []byte) error {
	if string(key) != "GhostRootIndexHead" {
		b.db.t.Fatalf("unexpected deletion %x", key)
	}
	if err := b.db.stopAt("delete"); err != nil {
		return err
	}
	b.db.invalidated = true
	return b.Batch.Delete(key)
}

func (b *headBatch) Write() error {
	b.db.observe()
	if err := b.db.stopAt("batch"); err != nil {
		return err
	}
	if err := b.Batch.Write(); err != nil {
		return err
	}
	b.db.acknowledged = true
	b.db.observe()
	return nil
}

// The writer needs a header chain, three head caches and its mutex. This
// fixture never starts the chain service, verifies a seal or runs a transaction.
func headFixture(t *testing.T, n uint64, nonces []uint64, fail string, history bool) *headProbe {
	t.Helper()
	p := &headProbe{Database: rawdb.NewMemoryDatabase(), t: t, fail: fail}
	t.Cleanup(func() { p.Close() })
	oldNumber := n
	if n > 0 {
		oldNumber--
	}
	p.old = types.NewBlock(&types.Header{Number: new(big.Int).SetUint64(oldNumber), Difficulty: big.NewInt(1)}, nil, nil, nil, trie.NewStackTrie(nil))
	old := p.old.Hash()
	rawdb.WriteBlock(p, p.old)
	rawdb.WriteHeadHeaderHash(p, old)
	rawdb.WriteHeadBlockHash(p, old)
	rawdb.WriteHeadFastBlockHash(p, old)
	rawdb.WriteCanonicalHash(p, old, oldNumber)
	if err := rawdb.WriteGhostRootIndexHead(p, oldNumber, old); err != nil {
		t.Fatal(err)
	}

	h := &types.Header{ParentHash: old, Number: new(big.Int).SetUint64(n), Difficulty: big.NewInt(1), Time: 1, BaseFee: big.NewInt(1)}
	ghosttree.GenesisHeaderFields().SetOn(h)
	var txs types.Transactions
	for _, nonce := range nonces {
		txs = append(txs, types.NewTx(&types.LegacyTx{Nonce: nonce, To: &common.Address{1}, Gas: 21000}))
	}
	p.next = types.NewBlock(h, txs, nil, nil, trie.NewStackTrie(nil))
	rawdb.WriteBlock(p, p.next)
	hc := &HeaderChain{chainDb: p, headerCache: lru.NewCache[common.Hash, *types.Header](8)}
	hc.SetCurrentHeader(p.old.Header())
	bc := &BlockChain{db: p, hc: hc, chainmu: syncx.NewClosableMutex(),
		txLookupCache: lru.NewCache[common.Hash, txLookup](8)}
	bc.currentBlock.Store(p.old.Header())
	bc.currentSnapBlock.Store(p.old.Header())
	bc.currentFinalBlock.Store(p.old.Header())
	bc.currentSafeBlock.Store(p.old.Header())
	if history {
		bc.treeHistory = ghosttree.NewHistory(p)
	}
	p.chain = bc
	return p
}

func (p *headProbe) publish() {
	if !p.chain.chainmu.TryLock() {
		p.t.Fatal("chain mutex unavailable")
	}
	defer p.chain.chainmu.Unlock()
	p.armed = true
	p.chain.writeHeadBlock(p.next)
	p.armed = false
	p.observe()
	if !p.started || !p.acknowledged || len(p.phases) != 3 {
		p.t.Fatal("missing batch")
	}
	if p.chain.CurrentBlock().Number.Uint64() != p.next.NumberU64() ||
		p.chain.CurrentHeader().Number.Uint64() != p.next.NumberU64() ||
		p.chain.CurrentSnapBlock().Number.Uint64() != p.next.NumberU64() {
		p.t.Fatal("wrong current height")
	}
}

func headList(values []string) string { return "[" + strings.Join(values, ", ") + "]" }

func (p *headProbe) row() string {
	t, n := p.t, p.next.NumberU64()
	idx := ".moved"
	if p.fail == "root" {
		idx = ".invalidated"
		if p.roots == 0 || !p.invalidated {
			t.Fatal("expected partial writes and index invalidation")
		}
	}
	root := "none"
	num, hash, ok, err := rawdb.ReadGhostRootIndexHead(p)
	if err != nil {
		t.Fatal(err)
	}
	if ok {
		root = fmt.Sprintf("some ⟨%d,%d⟩", num, p.id(hash))
	}
	history, tip := ".disabled", "none"
	if p.chain.treeHistory != nil {
		if len(p.next.Transactions()) == 0 {
			history = ".synced"
		} else {
			history = ".failed"
		}
		val, err := rawdb.ReadGhostTreeBlock(p, common.Hash{})
		if err != nil || len(val) != 40 {
			t.Fatalf("history head %x, err %v", val, err)
		}
		tip = fmt.Sprintf("some %d", p.id(common.BytesToHash(val[8:])))
	}
	hh, b := rawdb.ReadHeadHeader(p), rawdb.ReadHeadBlock(p)
	if hh == nil || b == nil || hh.Hash() != p.next.Hash() || b.Hash() != p.next.Hash() ||
		len(b.Transactions()) != len(p.next.Transactions()) {
		t.Fatal("incomplete stored block")
	}
	var txs, locations []string
	for j, tx := range p.next.Transactions() {
		if tx.Hash() != b.Transactions()[j].Hash() {
			t.Fatal("body order")
		}
		txs = append(txs, strconv.FormatUint(tx.Nonce(), 10))
		height := rawdb.ReadTxLookupEntry(p, tx.Hash())
		found, h, number, pos := rawdb.ReadTransaction(p, tx.Hash())
		if n == 0 {
			if height != nil || found != nil {
				t.Fatal("height-zero entry must read as absent")
			}
			locations = append(locations, "none")
			continue
		}
		if height == nil || *height != n || found == nil || found.Hash() != tx.Hash() {
			t.Fatal("transaction readback")
		}
		locations = append(locations, fmt.Sprintf("some ⟨%d,%d,%d⟩", p.id(h), number, pos))
	}
	return fmt.Sprintf("  ⟨⟨⟨%d,1⟩,%s⟩,%s,%s,\n    %s,\n    %s,\n    %s,%s,%s⟩", n, headList(txs), idx, history,
		headList(p.markers), headList(p.phases), root, tip, headList(locations))
}

func TestHeadProjection(t *testing.T) {
	var rows []string
	run := func(n uint64, nonces []uint64, fail string, history bool) {
		p := headFixture(t, n, nonces, fail, history)
		p.publish()
		rows = append(rows, p.row())
	}
	for _, n := range []uint64{0, 1, 255, 256, 65535, 65536, 1<<32 - 1, 1 << 32, 1<<63 - 1, 1 << 63, math.MaxUint64} {
		run(n, []uint64{3, 5, 3}, "", false)
	}
	run(1, nil, "", true)
	run(1, []uint64{8}, "", true)
	run(1, nil, "root", true)
	run(1, []uint64{4, 7}, "root", true)
	run(2, []uint64{9}, "root", false)
	text := "-- Generated by the compiled head writer overlay.\nimport HeadFixtures\n\nnamespace Ghost.HeadPublication\n\ndef observations : List Row := [\n" +
		strings.Join(rows, ",\n") + "\n]\n\nend Ghost.HeadPublication\n"
	if err := os.WriteFile(os.Getenv("GHOST_HEAD_ROWS"), []byte(text), 0600); err != nil {
		t.Fatal(err)
	}
	t.Log(len(rows), "ordered publication observations")
}

type headAncient struct {
	ethdb.Database
	data []byte
	skip bool
}

func (d headAncient) ReadAncients(fn func(ethdb.AncientReaderOp) error) error {
	if d.skip {
		return headFault
	}
	return fn(d)
}

func (d headAncient) Ancient(kind string, n uint64) ([]byte, error) {
	if kind != rawdb.ChainFreezerHashTable || n != 1 {
		panic("unexpected ancient lookup")
	}
	return d.data, nil
}

func TestHeadReaders(t *testing.T) {
	p := headFixture(t, 1, []uint64{2}, "", false)
	old, next := p.old.Hash(), p.next.Hash()
	tx := p.next.Transactions()[0]
	prior := &rawdb.LegacyTxLookupEntry{BlockHash: old, BlockIndex: 0, Index: 7}
	p.chain.txLookupCache.Add(tx.Hash(), txLookup{lookup: prior, transaction: tx})
	p.publish()
	cached, item, err := p.chain.GetTransactionLookup(tx.Hash())
	if err != nil || item != tx || cached != prior {
		t.Fatal("cache-hit path changed")
	}
	p.chain.txLookupCache.Purge()
	fresh, item, err := p.chain.GetTransactionLookup(tx.Hash())
	if err != nil || item == nil || item.Hash() != tx.Hash() || fresh == nil ||
		*fresh != (rawdb.LegacyTxLookupEntry{BlockHash: next, BlockIndex: 1, Index: 0}) {
		t.Fatal("cold lookup")
	}
	if val, ok := p.chain.txLookupCache.Peek(tx.Hash()); !ok || val.lookup != fresh {
		t.Fatal("missing cache fill")
	}
	if v, tx, err := p.chain.GetTransactionLookup(common.Hash{}); v != nil || tx != nil || err != nil {
		t.Fatal("missing transaction")
	}
	for _, test := range []struct {
		data []byte
		skip bool
		want common.Hash
	}{
		{nil, false, next}, {[]byte{}, false, next}, {old.Bytes(), false, old}, {old.Bytes(), true, common.Hash{}},
	} {
		if rawdb.ReadCanonicalHash(headAncient{p, test.data, test.skip}, 1) != test.want {
			t.Fatal("ancient precedence")
		}
	}
	lookupKey := append([]byte("l"), tx.Hash().Bytes()...)
	encoded, err := rlp.EncodeToBytes(&rawdb.LegacyTxLookupEntry{BlockHash: next, BlockIndex: 17, Index: 9})
	if err != nil || len(encoded) <= 32 {
		t.Fatal("legacy encoding")
	}
	for _, test := range []struct {
		data []byte
		want uint64
	}{
		{append(make([]byte, 30), 255), 255}, {next.Bytes(), 1}, {encoded, 17},
	} {
		if err := p.Put(lookupKey, test.data); err != nil {
			t.Fatal(err)
		}
		if got := rawdb.ReadTxLookupEntry(p, tx.Hash()); got == nil || *got != test.want {
			t.Fatal("legacy lookup")
		}
	}
	rawdb.DeleteBody(p, next, 1)
	if rawdb.ReadHeadBlock(p) != nil || rawdb.ReadHeadHeader(p) == nil {
		t.Fatal("body visibility")
	}
	rawdb.DeleteHeaderNumber(p, next)
	if rawdb.ReadHeadHeader(p) != nil {
		t.Fatal("number visibility")
	}
	for _, key := range []string{"LastBlock", "LastFast", "LastHeader"} {
		if err := p.Delete([]byte(key)); err != nil {
			t.Fatal(err)
		}
	}
	if rawdb.ReadHeadHeaderHash(p) != (common.Hash{}) || rawdb.ReadHeadBlockHash(p) != (common.Hash{}) ||
		rawdb.ReadHeadFastBlockHash(p) != (common.Hash{}) || rawdb.ReadHeadBlock(p) != nil {
		t.Fatal("empty marker")
	}
}

// log.Crit exits the process. Exercise each failed call in a disposable
// copy of this test binary. The child checks the old markers before the error.
func TestHeadCritical(t *testing.T) {
	const key = "GHOST_HEAD_CHILD"
	if site := os.Getenv(key); site != "" {
		p := headFixture(t, 1, []uint64{2, 4, 6}, site, false)
		p.publish()
		t.Fatal("critical failure returned")
	}
	for _, site := range []string{"put0", "put1", "put2", "put3", "put4", "put5", "put6", "delete", "batch"} {
		cmd := exec.Command(os.Args[0], "-test.run=^TestHeadCritical$")
		cmd.Env = append(os.Environ(), key+"="+site)
		output, err := cmd.CombinedOutput()
		var exit *exec.ExitError
		if !errors.As(err, &exit) || exit.ExitCode() != 1 ||
			!bytes.Contains(output, []byte("head test reached "+site+"\n")) ||
			bytes.Contains(output, []byte("--- FAIL")) {
			t.Fatalf("expected exit at %s, got %v\n%s", site, err, output)
		}
	}
	t.Log("9 critical exit cases")
}

// Check the ordinary public path as well. The blocks carry synthetic
// post-state and receipts. No execution or mining takes place.
func TestHeadAccepted(t *testing.T) {
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	genesis := ghost.InternalNetGenesis()
	if len(genesis.Alloc) != 0 {
		t.Fatal("expected empty genesis")
	}
	bc, err := NewBlockChain(db, &CacheConfig{TrieDirtyDisabled: true}, genesis, nil, ethash.NewFullFaker(), vm.Config{}, nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer bc.Stop()
	parent := bc.Genesis()
	for n := uint64(1); n <= 3; n++ {
		st, err := bc.State()
		if err != nil {
			t.Fatal(err)
		}
		h := &types.Header{ParentHash: parent.Hash(), Number: new(big.Int).SetUint64(n), Difficulty: big.NewInt(4),
			Time: parent.Time() + 1, Root: parent.Root(), GasLimit: parent.GasLimit(), BaseFee: big.NewInt(1)}
		ghosttree.GenesisHeaderFields().SetOn(h)
		tx := types.NewTx(&types.LegacyTx{Nonce: n, To: &common.Address{1}})
		receipts := types.Receipts{{Status: 1}}
		b := types.NewBlock(h, types.Transactions{tx}, nil, receipts, trie.NewStackTrie(nil))
		if status, err := bc.WriteBlockAndSetHead(b, receipts, nil, st, n%2 == 0); err != nil || status != CanonStatTy {
			t.Fatalf("publication %d returned %d, %v", n, status, err)
		}
		got, hash, number, pos := rawdb.ReadTransaction(db, tx.Hash())
		if got == nil || got.Hash() != tx.Hash() || hash != b.Hash() || number != n || pos != 0 {
			t.Fatal("transaction location")
		}
		stored, header := rawdb.ReadHeadBlock(db), rawdb.ReadHeadHeader(db)
		if stored == nil || header == nil || stored.Hash() != b.Hash() || header.Hash() != b.Hash() || rawdb.ReadCanonicalHash(db, n) != b.Hash() ||
			rawdb.ReadHeadFastBlockHash(db) != b.Hash() || bc.CurrentBlock().Hash() != b.Hash() ||
			bc.CurrentHeader().Hash() != b.Hash() || bc.CurrentSnapBlock().Hash() != b.Hash() {
			t.Fatal("head readback")
		}
		if rawdb.ReadCanonicalHash(db, n-1) != parent.Hash() {
			t.Fatal("preceding height was overwritten")
		}
		parent = b
	}
}
