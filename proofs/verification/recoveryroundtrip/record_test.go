// Run in core/state via an overlay. Capture both map layers, then close
// the database before reading the retained record and after recovery.
package state

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/crypto"
	"github.com/ethereum/go-ethereum/ethdb"
	"github.com/ethereum/go-ethereum/ethdb/pebble"
	"github.com/ethereum/go-ethereum/triedb"
	"github.com/ethereum/go-ethereum/triedb/pathdb"
)

func roundBytes(b []byte) string {
	return strings.ReplaceAll(fmt.Sprint(b), " ", ",")
}

func roundItem[K comparable](m map[K][]byte, key K) string {
	raw, ok := m[key]
	switch {
	case !ok:
		return "none"
	case raw == nil:
		return "some none"
	default:
		return "some (some " + roundBytes(raw) + ")"
	}
}

func TestStateRecoveryRoundTrip(t *testing.T) {
	check := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	dir := t.TempDir()
	ancient := filepath.Join(dir, "ancient")
	var db Database
	var disk ethdb.Database
	open := func() {
		kv, err := pebble.New(filepath.Join(dir, "state"), 16, 16, "", false, false)
		check(err)
		disk, err = rawdb.NewDatabaseWithFreezer(kv, ancient, "", false)
		check(err)
		db = NewDatabaseWithConfig(disk, &triedb.Config{PathDB: &pathdb.Config{StateHistory: 8}})
	}
	closeDB := func() {
		if db != nil {
			check(db.TrieDB().Close())
			check(disk.Close())
			db, disk = nil, nil
		}
	}
	open()
	defer closeDB()
	get := func(root common.Hash) *StateDB {
		s, err := New(root, db, nil)
		check(err)
		return s
	}
	save := func(s *StateDB, height uint64) common.Hash {
		root, err := s.Commit(height, false)
		check(err)
		check(db.TrieDB().Commit(root, false))
		return root
	}
	owner := common.Address{19: 42}
	addrHash := crypto.Keccak256Hash(owner[:])
	keys := []common.Hash{{31: 1}, {31: 2}, {31: 3}, {31: 4}}
	var hashes []common.Hash
	var labels []string
	for _, key := range keys {
		label := crypto.Keccak256Hash(key[:])
		hashes = append(hashes, label)
		labels = append(labels, label.Big().String())
	}
	slim := func(s *StateDB) string {
		raw := types.SlimAccountRLP(types.StateAccount{
			Nonce: s.GetNonce(owner), Balance: s.GetBalance(owner),
			Root: s.GetStorageRoot(owner), CodeHash: s.GetCodeHash(owner).Bytes(),
		})
		check(s.Error())
		return roundBytes(raw)
	}
	capture := func(s *StateDB) string {
		now := []string{roundItem(s.accounts, addrHash)}
		old := []string{roundItem(s.accountsOrigin, owner)}
		for _, label := range hashes {
			now = append(now, roundItem(s.storages[addrHash], label))
			old = append(old, roundItem(s.storagesOrigin[owner], label))
		}
		check(s.Error())
		return fmt.Sprintf("⟨[%s],[%s]⟩", strings.Join(now, ","), strings.Join(old, ","))
	}
	frame := func(root common.Hash) string {
		s := get(root)
		var words []string
		for _, key := range keys {
			v := s.GetState(owner, key)
			if s.GetCommittedState(owner, key) != v {
				t.Fatal("committed read differs")
			}
			words = append(words, v.Big().String())
		}
		id := rawdb.ReadPersistentStateID(disk)
		if index := rawdb.ReadStateID(disk, root); index == nil || *index != id {
			t.Fatal("unexpected persistent state ID")
		}
		return fmt.Sprintf("⟨%d,%s,%s,%s,[%s]⟩", id, root.Big(), s.GetStorageRoot(owner).Big(),
			slim(s), strings.Join(words, ","))
	}
	// Entries use the zero-based key index followed by its new word.
	apply := func(s *StateDB, nonce uint64, changes [][2]int) string {
		var inputs []string
		s.SetNonce(owner, nonce)
		for _, change := range changes {
			i, v := change[0], change[1]
			s.SetState(owner, keys[i], common.Hash{30: byte(v >> 8), 31: byte(v)})
			inputs = append(inputs, fmt.Sprintf("(%s,%d)", labels[i], v))
		}
		s.Finalise(false)
		s.IntermediateRoot(false)
		check(s.Error())
		return fmt.Sprintf("⟨.trie,[%s],%s⟩", strings.Join(inputs, ","), slim(s))
	}
	s := get(types.EmptyRootHash)
	apply(s, 1, [][2]int{{0, 127}, {2, 256}, {3, 55}})
	parent := save(s, 11)
	before := frame(parent)
	s = get(parent)
	x := apply(s, 2, [][2]int{{0, 3}, {0, 128}, {1, 255}, {2, 256}, {3, 17}, {3, 55}})
	copied := s.Copy()
	first := capture(copied)
	if capture(s) != first {
		t.Fatal("copy differs from source")
	}
	y := apply(copied, 3, [][2]int{{0, 19}, {1, 0}, {1, 512}, {2, 0}, {3, 55}})
	last := capture(copied)
	child := save(copied, 25)
	closeDB()

	freezer, err := rawdb.NewStateFreezer(ancient, true)
	check(err)
	meta, accounts, storage, accountData, slotData, err := rawdb.ReadStateHistory(freezer, 2)
	check(err)
	check(freezer.Close())
	archive := fmt.Sprintf("⟨%s,%s,%s,%s,%s⟩", roundBytes(meta), roundBytes(accounts),
		roundBytes(storage), roundBytes(accountData), roundBytes(slotData))

	open()
	after := frame(child)
	ok, err := db.TrieDB().Recoverable(parent)
	check(err)
	if !ok {
		t.Fatal("parent should be retained")
	}
	check(db.TrieDB().Recover(parent))
	closeDB()
	open()
	back := frame(parent)
	if back != before || rawdb.ReadStateID(disk, child) != nil {
		t.Fatal("reopened parent or discarded state ID differs")
	}
	out := "-- Generated by the file-backed StateDB and path history overlay.\n" +
		"import RoundTrials\n\nnamespace Ghost.RecoveryRoundtrip\n\ndef observed : Trial :=\n" +
		fmt.Sprintf("  ⟨%s,[%s],\n   ", owner.Big(), strings.Join(labels, ",")) +
		strings.Join([]string{x, y, first, last, before, after, back, archive}, ",\n   ") +
		"⟩\n\nend Ghost.RecoveryRoundtrip\n"
	check(os.WriteFile(os.Getenv("GHOST_ROUND_TRIP"), []byte(out), 0600))
}
