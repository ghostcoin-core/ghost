// Overlay in core/state. Observe the live object, not a replacement StateDB.
package state

import (
	"errors"
	"fmt"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state/snapshot"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/crypto"
	"github.com/ethereum/go-ethereum/ethdb"
	"github.com/ethereum/go-ethereum/ethdb/pebble"
	"github.com/ethereum/go-ethereum/rlp"
	"github.com/ethereum/go-ethereum/trie/trienode"
	"github.com/ethereum/go-ethereum/triedb"
	"github.com/ethereum/go-ethereum/triedb/hashdb"
	"github.com/ethereum/go-ethereum/triedb/pathdb"
	"github.com/holiman/uint256"
)

var slotOwner = common.Address{0x11}
var slotOther = common.Address{0x22}

func slotNumber(n int) common.Hash {
	return common.BigToHash(big.NewInt(int64(n)))
}

func slotOption(m Storage, k common.Hash) string {
	if v, ok := m[k]; ok {
		return "some " + v.Big().String()
	}
	return "none"
}

func slotEncoded(t *testing.T, m map[common.Hash][]byte, k common.Hash) string {
	b, ok := m[crypto.Keccak256Hash(k[:])]
	if !ok {
		return "none"
	}
	if b == nil {
		return "some 0"
	}
	var value []byte
	if err := rlp.DecodeBytes(b, &value); err != nil || len(value) == 0 || len(value) > 32 || value[0] == 0 {
		t.Fatal("invalid staged slot")
	}
	return "some " + common.BytesToHash(value).Big().String()
}

type slotSnapshot struct {
	snapshot.Snapshot
	fallback bool
	reads    int
}

func (s *slotSnapshot) Storage(a, k common.Hash) ([]byte, error) {
	s.reads++
	if s.fallback {
		return nil, errors.New("snapshot unavailable in test")
	}
	return s.Snapshot.Storage(a, k)
}

type slotStore struct {
	*testing.T
	dir, scheme, source string
	disk                ethdb.Database
	db                  Database
	tree                *snapshot.Tree
	snap                *slotSnapshot
	state               *StateDB
	base                Storage
	height              uint64
	origins             []string
}

func (r *slotStore) open(root common.Hash) {
	store, err := pebble.New(r.dir, 16, 16, "", false, false)
	if err != nil {
		r.Fatal(err)
	}
	r.disk = rawdb.NewDatabase(store)
	config := &triedb.Config{HashDB: &hashdb.Config{}}
	if r.scheme == rawdb.PathScheme {
		config = &triedb.Config{PathDB: &pathdb.Config{}}
	}
	r.db = NewDatabaseWithConfig(r.disk, config)
	if r.db.TrieDB().Scheme() != r.scheme {
		r.Fatal("wrong scheme")
	}
	if r.source != "trie" && r.height != 0 {
		r.tree, err = snapshot.New(snapshot.Config{CacheSize: 1}, r.disk, r.db.TrieDB(), root)
		if err != nil {
			r.Fatal(err)
		}
	}
	r.state, err = New(root, r.db, r.tree)
	if err != nil {
		r.Fatal(err)
	}
	if r.tree != nil {
		if r.state.snap == nil {
			r.Fatal("snapshot not built")
		}
		r.snap = &slotSnapshot{Snapshot: r.state.snap, fallback: r.source == "fallback"}
		r.state.snap = r.snap
	}
	// Sample the newly opened block's base on a copy. This must leave all
	// four live caches cold until the first write.
	r.base = make(Storage)
	peek := r.state.Copy()
	for i := 1; i <= 4; i++ {
		k := slotNumber(i)
		r.base[k] = peek.GetState(slotOwner, k)
	}
	if err := peek.Error(); err != nil {
		r.Fatal(err)
	}
}

func (r *slotStore) close() {
	if r.disk == nil {
		return
	}
	if r.tree != nil {
		r.tree.Release()
		r.tree = nil
	}
	if err := r.db.TrieDB().Close(); err != nil {
		r.Fatal(err)
	}
	if err := r.disk.Close(); err != nil {
		r.Fatal(err)
	}
	r.disk = nil
}

func (r *slotStore) reopen() {
	r.height++
	root, err := r.state.Commit(r.height, false)
	if err != nil {
		r.Fatal(err)
	}
	if err := r.db.TrieDB().Commit(root, false); err != nil {
		r.Fatal(err)
	}
	r.close()
	r.open(root)
}

func (r *slotStore) frame() string {
	s := r.state
	obj := s.getDeletedStateObject(slotOwner)
	live := obj != nil && !obj.deleted
	_, cleared := s.stateObjectsDestruct[slotOwner]
	_, waiting := s.stateObjectsPending[slotOwner]
	// Query both public methods through an independent deep copy. Peeking
	// at a cold key on the live object would warm its originStorage.
	peek := s.Copy()
	if obj != nil {
		peek.stateObjects[slotOwner] = obj.deepCopy(peek)
	}
	cells := make([]string, 0, 4)
	for i := 1; i <= 4; i++ {
		k := slotNumber(i)
		base := r.base[k].Big()
		trieValue := new(big.Int)
		var origin, pending, dirty Storage
		if live {
			origin, pending, dirty = obj.originStorage, obj.pendingStorage, obj.dirtyStorage
			tr, err := peek.stateObjects[slotOwner].getTrie()
			if err != nil {
				r.Fatal(err)
			}
			b, err := tr.GetStorage(slotOwner, k[:])
			if err != nil {
				r.Fatal(err)
			}
			trieValue.SetBytes(b)
		}
		account := crypto.Keccak256Hash(slotOwner[:])
		next := slotEncoded(r.T, s.storages[account], k)
		first := slotEncoded(r.T, s.storagesOrigin[slotOwner], k)
		got := peek.GetState(slotOwner, k)
		old := peek.GetCommittedState(slotOwner, k)
		cells = append(cells, fmt.Sprintf("(⟨%s,%s,%s,%s,%s,%s,%s⟩,%s,%s)", base, trieValue,
			slotOption(origin, k), slotOption(pending, k), slotOption(dirty, k), next, first, got.Big(), old.Big()))
	}
	if peek.GetState(slotOther, slotNumber(1)) != slotNumber(99) || peek.GetCommittedState(slotOther, slotNumber(1)) != slotNumber(99) {
		r.Fatal("unrelated storage changed")
	}
	if s.Error() != nil || peek.Error() != nil {
		r.Fatalf("storage read: %v %v", s.Error(), peek.Error())
	}
	return fmt.Sprintf("⟨%t,%t,%t,[%s]⟩", live, cleared, waiting, strings.Join(cells, ","))
}

type slotTx struct {
	writes                                     [][2]int
	create, destruct, touched, prune, reverted bool
}

func (r *slotStore) apply(tx slotTx) string {
	s := r.state
	save := s.Snapshot()
	if tx.create {
		s.CreateAccount(slotOwner)
	}
	var writes, changes []string
	for _, x := range tx.writes {
		s.SetState(slotOwner, slotNumber(x[0]), slotNumber(x[1]))
		writes = append(writes, fmt.Sprintf("(%d,%d)", x[0], x[1]))
	}
	if tx.touched {
		s.SetNonce(slotOwner, s.GetNonce(slotOwner)+1)
	}
	if tx.destruct {
		s.SelfDestruct(slotOwner)
	}
	for _, entry := range s.journal.entries {
		if change, ok := entry.(storageChange); ok {
			if *change.account != slotOwner {
				r.Fatal("unexpected storage owner")
			}
			changes = append(changes, fmt.Sprintf("(%s,%s)", change.key.Big(), change.prevalue.Big()))
		}
	}
	during := r.frame()
	empty := s.Empty(slotOwner)
	if tx.reverted {
		s.RevertToSnapshot(save)
	}
	s.Finalise(tx.prune)
	if len(s.journal.entries) != 0 || len(s.validRevisions) != 0 {
		r.Fatal("open transaction after finalization")
	}
	return fmt.Sprintf("⟨.tx ⟨%t,[%s],%t,%t,%t,%t,%t⟩,some (%s,[%s]),%s⟩", tx.create,
		strings.Join(writes, ","), tx.destruct, tx.touched, tx.prune, empty, tx.reverted, during, strings.Join(changes, ","), r.frame())
}

func (r *slotStore) trace() string {
	defer r.close()
	r.open(types.EmptyRootHash)
	r.state.SetBalance(slotOwner, uint256.NewInt(1))
	r.state.SetState(slotOwner, slotNumber(1), slotNumber(17))
	r.state.SetState(slotOwner, slotNumber(2), slotNumber(510))
	r.state.SetState(slotOwner, slotNumber(4), common.Hash{0: 128, 31: 29})
	r.state.SetBalance(slotOther, uint256.NewInt(1))
	r.state.SetState(slotOther, slotNumber(1), slotNumber(99))
	r.reopen()
	start := r.frame()
	if r.snap != nil {
		r.snap.reads = 0
	}
	var steps []string
	tx := func(x slotTx) { steps = append(steps, r.apply(x)) }
	root := func() {
		r.state.IntermediateRoot(false)
		steps = append(steps, "⟨.root,none,"+r.frame()+"⟩")
	}
	commit := func() {
		r.originsAtCommit()
		r.reopen()
		steps = append(steps, "⟨.commit,none,"+r.frame()+"⟩")
	}
	tx(slotTx{writes: [][2]int{{1, 17}, {3, 0}}})
	obj := r.state.getStateObject(slotOwner)
	if (obj.trie == nil) != (r.source == "snapshot") || (r.snap != nil && r.snap.reads < 2) {
		r.Fatal("cold access did not exercise intended storage backend")
	}
	tx(slotTx{writes: [][2]int{{1, 42}, {3, 255}, {2, 0}, {1, 43}, {1, 43}}})
	tx(slotTx{writes: [][2]int{{1, 29}, {2, 500}, {1, 27}}, reverted: true})
	tx(slotTx{writes: [][2]int{{1, 17}, {4, 0}}})
	root()
	root()
	tx(slotTx{writes: [][2]int{{1, 18}, {2, 65535}, {3, 0}}})
	root()
	tx(slotTx{create: true, writes: [][2]int{{1, 555}, {2, 22}}, reverted: true})
	tx(slotTx{writes: [][2]int{{2, 0}, {3, 257}, {4, 0}}})
	commit()
	tx(slotTx{writes: [][2]int{{3, 1234}}, destruct: true, reverted: true})
	tx(slotTx{destruct: true})
	tx(slotTx{writes: [][2]int{{3, 0}, {1, 2}}})
	root()
	tx(slotTx{create: true, writes: [][2]int{{4, 7}}, prune: true})
	tx(slotTx{create: true, writes: [][2]int{{3, 258}, {2, 128}}, touched: true, prune: true})
	root()
	tx(slotTx{create: true, writes: [][2]int{{2, 65536}}, reverted: true})
	commit()
	tx(slotTx{destruct: true})
	commit()
	tx(slotTx{writes: [][2]int{{1, 7}}, reverted: true})
	tx(slotTx{writes: [][2]int{{4, 128}}, touched: true, prune: true})
	root()
	commit()
	return fmt.Sprintf("⟨%s,[\n  %s]⟩", start, strings.Join(steps, ",\n  "))
}

func TestStateFinalTrace(t *testing.T) {
	var expected string
	var allOrigins []string
	for _, scheme := range []string{rawdb.HashScheme, rawdb.PathScheme} {
		var byScheme string
		for _, source := range []string{"trie", "snapshot", "fallback"} {
			t.Run(scheme+"/"+source, func(t *testing.T) {
				r := slotStore{T: t, dir: t.TempDir(), scheme: scheme, source: source}
				got := r.trace()
				rows := strings.Join(r.origins, ",\n  ")
				if byScheme == "" {
					byScheme = rows
					allOrigins = append(allOrigins, rows)
				}
				if rows != byScheme {
					t.Fatal("lookup paths produced different origins")
				}
				if expected == "" {
					expected = got
				}
				if got != expected {
					t.Fatal("backend results differ")
				}
			})
		}
	}
	if !t.Failed() {
		originData := "-- Generated by record_test.go before and after handleDestruction on a copy.\nimport StateWire\n\nnamespace Ghost.StateFinal\n\n" +
			"def observedOrigin : List OriginTrial := [\n  " + strings.Join(allOrigins, ",\n  ") + "]\n\n" +
			"def observedBytes : List WireTrial := [\n  " + strings.Join(slotBytes(t), ",\n  ") + "]\n\nend Ghost.StateFinal\n"
		if err := os.WriteFile(os.Getenv("SLOT_WIRE"), []byte(originData), 0600); err != nil {
			t.Fatal(err)
		}
		out := "-- Generated by record_test.go against six disk and lookup combinations.\nimport StateTrials\n\nnamespace Ghost.StateFinal\n\ndef observed : Trial :=\n  " + expected + "\n\nend Ghost.StateFinal\n"
		if err := os.WriteFile(os.Getenv("SLOT_FRAMES"), []byte(out), 0600); err != nil {
			t.Fatal(err)
		}
	}
}

// Observe the supplemental metadata pass separately from the real commit.
// A copy is needed because Commit discards the origin maps on success.
func (r *slotStore) originsAtCommit() {
	s := r.state.Copy()
	// Commit runs on the original StateDB. Match its exact incoming
	// metadata independently of what Copy preserves on this node version.
	s.accountsOrigin = copySet(r.state.accountsOrigin)
	s.storagesOrigin = copy2DSet(r.state.storagesOrigin)
	s.IntermediateRoot(false)
	_, cleared := s.stateObjectsDestruct[slotOwner]
	before := make([]string, 4)
	for i := range before {
		before[i] = slotEncoded(r.T, s.storagesOrigin[slotOwner], slotNumber(i+1))
	}
	incomplete, err := s.handleDestruction(trienode.NewMergedNodeSet())
	if err != nil {
		r.Fatal(err)
	}
	_, aborted := incomplete[slotOwner]
	if aborted {
		r.Fatal("short fixture not fully enumerated")
	}
	for i, old := range before {
		key := slotNumber(i + 1)
		now := slotEncoded(r.T, s.storagesOrigin[slotOwner], key)
		r.origins = append(r.origins, fmt.Sprintf("⟨%t,%t,%s,%s,%t,%s⟩", r.scheme == rawdb.PathScheme, cleared,
			r.base[key].Big(), old, aborted, now))
	}
}

func stateByteList(xs []byte) string {
	return strings.ReplaceAll(fmt.Sprint(xs), " ", ",")
}

func slotBytes(t *testing.T) []string {
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	backing := NewDatabase(db)
	defer backing.TrieDB().Close()
	s, err := New(types.EmptyRootHash, backing, nil)
	if err != nil {
		t.Fatal(err)
	}
	words := []common.Hash{{}, {31: 1}, {31: 127}, {31: 128}, {31: 255}, {30: 1}, {30: 128, 31: 1}, {1: 1}, {0: 255, 31: 17}}
	s.SetBalance(slotOwner, uint256.NewInt(1))
	s.SetState(slotOwner, slotNumber(0), slotNumber(42))
	s.IntermediateRoot(false)
	for i, value := range words {
		s.SetState(slotOwner, slotNumber(i), value)
	}
	s.IntermediateRoot(false)
	staged := s.storages[crypto.Keccak256Hash(slotOwner[:])]
	root, err := s.Commit(1, false)
	if err != nil {
		t.Fatal(err)
	}
	s, err = New(root, backing, nil)
	if err != nil {
		t.Fatal(err)
	}
	var rows []string
	for i, value := range words {
		key := slotNumber(i)
		b, ok := staged[crypto.Keccak256Hash(key[:])]
		if !ok {
			t.Fatal("missing staged write")
		}
		wire := "none"
		if b != nil {
			wire = "some " + stateByteList(b)
		}
		got := s.GetCommittedState(slotOwner, key)
		if value != got || s.Error() != nil {
			t.Fatal("byte readback failed")
		}
		rows = append(rows, fmt.Sprintf("⟨%s,%s,%s,%s⟩", stateByteList(value[:]),
			stateByteList(common.TrimLeftZeroes(value[:])), wire, stateByteList(got[:])))
	}
	return rows
}
