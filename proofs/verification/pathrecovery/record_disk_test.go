// External overlay test. Use the ordinary StateDB and the persistent
// trie database, then inspect the retained freezer between clean opens.
package pathdb_test

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/crypto"
	"github.com/ethereum/go-ethereum/ethdb"
	"github.com/ethereum/go-ethereum/ethdb/pebble"
	"github.com/ethereum/go-ethereum/rlp"
	"github.com/ethereum/go-ethereum/triedb"
	"github.com/ethereum/go-ethereum/triedb/pathdb"
	"github.com/holiman/uint256"
)

var historyOwners = []common.Address{{19: 1}, {19: 2}, {19: 3}}
var historyKeys = []common.Hash{{31: 1}, {31: 2}}

type historyStore struct {
	*testing.T
	directory string
	disk      ethdb.Database
	db        state.Database
}

func (r *historyStore) open() {
	store, err := pebble.New(filepath.Join(r.directory, "state"), 16, 16, "", false, false)
	if err != nil {
		r.Fatal(err)
	}
	r.disk, err = rawdb.NewDatabaseWithFreezer(store, filepath.Join(r.directory, "ancient"), "", false)
	if err != nil {
		r.Fatal(err)
	}
	r.db = state.NewDatabaseWithConfig(r.disk, &triedb.Config{PathDB: &pathdb.Config{StateHistory: 8}})
}

func (r *historyStore) close() {
	if r.db == nil {
		return
	}
	if err := r.db.TrieDB().Close(); err != nil {
		r.Fatal(err)
	}
	if err := r.disk.Close(); err != nil {
		r.Fatal(err)
	}
	r.disk, r.db = nil, nil
}

func (r *historyStore) current(root common.Hash) *state.StateDB {
	s, err := state.New(root, r.db, nil)
	if err != nil {
		r.Fatal(err)
	}
	return s
}

func (r *historyStore) measure(root common.Hash) string {
	s := r.current(root)
	var rows []string
	for _, addr := range historyOwners {
		var slim []byte
		storageRoot := s.GetStorageRoot(addr)
		if s.Exist(addr) {
			slim = types.SlimAccountRLP(types.StateAccount{
				Nonce: s.GetNonce(addr), Balance: s.GetBalance(addr), Root: storageRoot,
				CodeHash: s.GetCodeHash(addr).Bytes(),
			})
			full, err := types.FullAccount(slim)
			if err != nil || full.Root != storageRoot {
				r.Fatal("account round trip")
			}
		}
		var old []string
		for _, key := range historyKeys {
			v := s.GetState(addr, key)
			if s.GetCommittedState(addr, key) != v {
				r.Fatal("unsettled value")
			}
			var data []byte
			if v != (common.Hash{}) {
				enc, err := rlp.EncodeToBytes(common.TrimLeftZeroes(v[:]))
				if err != nil {
					r.Fatal(err)
				}
				data = enc
			}
			old = append(old, pathdb.ProjectHistoryBytes(data))
		}
		rows = append(rows, fmt.Sprintf("⟨%s,%s,%s,%s,%s⟩", addr.Big(), pathdb.ProjectHistoryBytes(slim),
			storageRoot.Big(), old[0], old[1]))
	}
	if err := s.Error(); err != nil {
		r.Fatal(err)
	}
	return fmt.Sprintf("⟨%d,%s,[%s]⟩", rawdb.ReadPersistentStateID(r.disk), root.Big(), strings.Join(rows, ","))
}

func (r *historyStore) candidates(roots []common.Hash) string {
	var checks []string
	for _, root := range roots {
		ok, err := r.db.TrieDB().Recoverable(root)
		if err != nil {
			r.Fatal(err)
		}
		id := "none"
		if n := rawdb.ReadStateID(r.disk, root); n != nil {
			id = fmt.Sprintf("some %d", *n)
		}
		checks = append(checks, fmt.Sprintf("(%s,%t)", id, ok))
	}
	return "[" + strings.Join(checks, ",") + "]"
}

func (r *historyStore) history(count uint64) []string {
	freezer, err := rawdb.NewStateFreezer(filepath.Join(r.directory, "ancient"), true)
	if err != nil {
		r.Fatal(err)
	}
	defer freezer.Close()
	head, err := freezer.Ancients()
	if err != nil || head != count {
		r.Fatalf("history head %d, expected %d: %v", head, count, err)
	}
	var rows []string
	for id := uint64(2); id <= head; id++ {
		rows = append(rows, pathdb.ProjectRecoveryHistory(r.T, freezer, id))
	}
	return rows
}

func TestPathHistoryDisk(t *testing.T) {
	r := historyStore{T: t, directory: t.TempDir()}
	r.open()
	defer r.close()
	var roots []common.Hash
	var all []string
	a, b, c := historyOwners[0], historyOwners[1], historyOwners[2]
	k, l := historyKeys[0], historyKeys[1]
	save := func(s *state.StateDB, height uint64) {
		s.Finalise(false)
		root, err := s.Commit(height, false)
		if err != nil {
			t.Fatal(err)
		}
		if err := r.db.TrieDB().Commit(root, false); err != nil {
			t.Fatal(err)
		}
		roots = append(roots, root)
		all = append(all, r.measure(root))
	}
	s := r.current(types.EmptyRootHash)
	s.SetBalance(a, uint256.NewInt(31))
	s.SetState(a, k, common.Hash{31: 17})
	s.SetState(a, l, common.Hash{30: 1, 31: 254})
	s.SetNonce(b, 2)
	s.SetState(b, k, common.Hash{31: 44})
	save(s, 11)

	s = r.current(roots[0])
	s.SetNonce(a, 3)
	s.SetState(a, k, common.Hash{31: 19})
	s.SetState(a, l, common.Hash{})
	s.SelfDestruct(b)
	s.SetNonce(c, 7)
	s.SetState(c, l, common.Hash{31: 129})
	save(s, 25)

	s = r.current(roots[1])
	s.SelfDestruct(a)
	s.SetNonce(b, 5)
	s.SetState(b, k, common.Hash{31: 128})
	s.SetState(c, l, common.Hash{31: 5})
	save(s, 42)

	s = r.current(roots[2])
	s.SetNonce(a, 9)
	s.SetState(a, l, common.Hash{31: 222})
	s.SetNonce(b, 6)
	s.SetState(b, k, common.Hash{})
	s.SelfDestruct(c)
	save(s, 61)
	r.close()
	archives := r.history(4)
	r.open()
	if r.measure(roots[3]) != all[3] {
		t.Fatal("wrong disk layer before recovery")
	}
	before := r.candidates(roots)
	if err := r.db.TrieDB().Recover(roots[0]); err != nil {
		t.Fatal(err)
	}
	if r.measure(roots[0]) != all[0] {
		t.Fatal("recovered image differs")
	}
	after := r.candidates(roots)
	r.close()
	r.history(1)
	r.open()
	restored := r.measure(roots[0])
	if restored != all[0] || r.candidates(roots) != after {
		t.Fatal("recovery not retained on disk")
	}
	fmtRoot := func(k common.Hash) string { return crypto.Keccak256Hash(k[:]).Big().String() }
	out := "-- Generated by the path history overlays from five real freezer tables.\nimport HistoryTrials\n\nnamespace Ghost.PathRecovery\n\n" +
		"def flagged : Encoded :=\n  " + pathdb.ProjectFlaggedHistory(t) + "\n\n" +
		"def actual : Trial :=\n  ⟨" + fmtRoot(k) + "," + fmtRoot(l) + "," + types.EmptyRootHash.Big().String() + ",\n   [" +
		strings.Join(all, ",\n    ") + "],\n   [" + strings.Join(archives, ",\n    ") + "],\n   " + before + "," + after + ",\n   " + restored + "⟩\n\nend Ghost.PathRecovery\n"
	if err := os.WriteFile(os.Getenv("HISTORY_TRIAL"), []byte(out), 0600); err != nil {
		t.Fatal(err)
	}
}
