// This overlay runs the real state update, copy and commit code on private
// temporary databases. Numeric labels describe the generated fixture only.
package state

import (
	"bytes"
	"fmt"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/crypto"
	"github.com/ethereum/go-ethereum/rlp"
	"github.com/ethereum/go-ethereum/triedb"
	"github.com/ethereum/go-ethereum/triedb/hashdb"
	"github.com/ethereum/go-ethereum/triedb/pathdb"
)

// Two account nonces and two slots of the first account. Zero slots
// represent deletion. New values alternate around the RLP byte boundary.
type copyUpdate struct {
	owner, fresh, used, free, copies uint64
}

func copyRecord(t *testing.T, scheme string, steps []copyUpdate) string {
	t.Helper()
	owner, fresh := common.Address{0x11}, common.Address{0x29}
	a, b := common.Hash{31: 4}, common.Hash{31: 7}
	ownerHash, freshHash := crypto.Keccak256Hash(owner[:]), crypto.Keccak256Hash(fresh[:])
	aHash, bHash := crypto.Keccak256Hash(a[:]), crypto.Keccak256Hash(b[:])
	opts := rawdb.OpenOptions{Directory: t.TempDir(), AncientsDirectory: t.TempDir(), Cache: 16, Handles: 16}
	cfg := &triedb.Config{HashDB: &hashdb.Config{}}
	if scheme == rawdb.PathScheme {
		cfg = &triedb.Config{PathDB: &pathdb.Config{StateHistory: 16}}
	}
	check := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	open := func() (Database, func()) {
		disk, err := rawdb.Open(opts)
		check(err)
		db := NewDatabaseWithConfig(disk, cfg)
		return db, func() { check(db.TrieDB().Close()); check(disk.Close()) }
	}
	state := func(db Database, root common.Hash) *StateDB {
		s, err := New(root, db, nil)
		check(err)
		return s
	}
	commit := func(db Database, s *StateDB, n uint64) common.Hash {
		root, err := s.Commit(n, false)
		check(err)
		check(db.TrieDB().Commit(root, false))
		return root
	}
	// Zero means an unrecorded key. One means an original nil
	// (absent in the parent). Nonempty values have their label plus two.
	tag := func(raw []byte, ok, account bool) uint64 {
		if !ok {
			return 0
		}
		if raw == nil {
			return 1
		}
		if account {
			obj, err := types.FullAccount(raw)
			check(err)
			if !bytes.Equal(raw, types.SlimAccountRLP(*obj)) {
				t.Fatal("account bytes changed")
			}
			return 2 + obj.Nonce
		}
		var v uint64
		check(rlp.DecodeBytes(raw, &v))
		return 2 + v
	}
	account := func(m map[common.Address][]byte, k common.Address) uint64 {
		v, ok := m[k]
		return tag(v, ok, true)
	}
	item := func(m map[common.Hash][]byte, k common.Hash, acc bool) uint64 {
		v, ok := m[k]
		return tag(v, ok, acc)
	}
	capture := func(s *StateDB) string {
		check(s.Error())
		return fmt.Sprintf("[%d,%d,%d,%d,%d,%d,%d,%d]",
			item(s.accounts, ownerHash, true), item(s.accounts, freshHash, true),
			item(s.storages[ownerHash], aHash, false), item(s.storages[ownerHash], bHash, false),
			account(s.accountsOrigin, owner), account(s.accountsOrigin, fresh),
			item(s.storagesOrigin[owner], aHash, false), item(s.storagesOrigin[owner], bHash, false))
	}
	read := func(s *StateDB) string {
		data := fmt.Sprintf("[%d,%d,%d,%d]", s.GetNonce(owner), s.GetNonce(fresh),
			s.GetState(owner, a).Big().Uint64(), s.GetState(owner, b).Big().Uint64())
		check(s.Error())
		return data
	}
	var inputs, frames []string
	var parent, child common.Hash
	func() {
		db, closeDB := open()
		defer closeDB()
		start := state(db, types.EmptyRootHash)
		start.SetNonce(owner, 1)
		start.SetState(owner, a, common.Hash{31: 127})
		parent = commit(db, start, 1)
		s := state(db, parent)
		frames = append(frames, capture(s.Copy()))
		for _, w := range steps {
			inputs = append(inputs, fmt.Sprintf("⟨%d,%d,%d,%d,%d⟩", w.owner, w.fresh, w.used, w.free, w.copies))
			s.SetNonce(owner, w.owner)
			s.SetNonce(fresh, w.fresh)
			s.SetState(owner, a, common.Hash{31: byte(w.used)})
			s.SetState(owner, b, common.Hash{31: byte(w.free)})
			s.IntermediateRoot(false)
			frames = append(frames, capture(s))
			for j := uint64(0); j < w.copies; j++ {
				other := s
				s = s.Copy()
				other.SetNonce(owner, 99)
				other.SetState(owner, a, common.Hash{31: 99})
				other.IntermediateRoot(false)
				frames = append(frames, capture(s))
			}
		}
		child = commit(db, s, 2)
	}()
	db, closeDB := open()
	defer closeDB()
	current := read(state(db, child))
	if scheme == rawdb.PathScheme {
		check(db.TrieDB().Recover(parent))
	}
	restored := state(db, parent)
	if restored.Exist(fresh) {
		t.Fatal("new account retained in parent")
	}
	return fmt.Sprintf("⟨[%s],[%s],%s,%s⟩", strings.Join(inputs, ","), strings.Join(frames, ","), current, read(restored))
}

func TestCopyProjection(t *testing.T) {
	plans := [][]copyUpdate{
		{{2, 1, 128, 1, 0}},
		{{2, 2, 0, 255, 2}, {3, 3, 1, 0, 1}},
		{{3, 1, 255, 127, 1}, {4, 2, 0, 128, 0}, {5, 3, 127, 0, 3}},
		{{2, 1, 1, 255, 2}, {3, 2, 128, 0, 2}, {4, 3, 0, 127, 1}, {5, 4, 255, 128, 2}},
	}
	var rows []string
	for i, plan := range plans {
		a := copyRecord(t, rawdb.HashScheme, plan)
		b := copyRecord(t, rawdb.PathScheme, plan)
		if a != b {
			t.Fatalf("history %d differs across schemes", i)
		}
		rows = append(rows, a)
	}
	out := "-- Generated by the file-backed state copy overlay.\nimport CopyProbe\n\nnamespace Ghost.StateCopy\n\ndef observed : List Probe := [\n  " + strings.Join(rows, ",\n  ") + "\n]\n\nend Ghost.StateCopy\n"
	if err := os.WriteFile(os.Getenv("GHOST_COPY_ROWS"), []byte(out), 0600); err != nil {
		t.Fatal(err)
	}
	t.Logf("%d histories matched on hash and path stores", len(rows))
}
