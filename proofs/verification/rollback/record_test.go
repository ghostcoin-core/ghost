// Overlay only. All state is in memory and the test emits Lean literals.
package state

import (
	"bytes"
	"fmt"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/triedb"
	"github.com/ethereum/go-ethereum/triedb/hashdb"
	"github.com/ethereum/go-ethereum/triedb/pathdb"
	"github.com/holiman/uint256"
)

func rollbackDB(t *testing.T) *StateDB {
	t.Helper()
	s, err := New(types.EmptyRootHash, NewDatabase(rawdb.NewMemoryDatabase()), nil)
	if err != nil {
		t.Fatal(err)
	}
	return s
}

func rollbackList(xs []string) string { return "[" + strings.Join(xs, ", ") + "]" }

func rollbackRevisions(s *StateDB) string {
	var revs []string
	for _, r := range s.validRevisions {
		revs = append(revs, fmt.Sprintf("⟨%d, %d⟩", r.id, r.journalIndex))
	}
	return rollbackList(revs)
}

func rollbackLogs(s *StateDB, tx common.Hash) string {
	var logs []string
	for _, l := range s.logs[tx] {
		if l.TxHash != tx || len(l.Data) != 1 {
			panic("unexpected local log fields")
		}
		logs = append(logs, fmt.Sprintf("(%d, %d)", l.Index, l.Data[0]))
	}
	return rollbackList(logs)
}

func rollbackStale(t *testing.T, s *StateDB, id int) {
	t.Helper()
	defer func() {
		if got := fmt.Sprint(recover()); got != fmt.Sprintf("revision id %d cannot be reverted", id) {
			t.Fatalf("expected invalid revision %d, got %s", id, got)
		}
	}()
	s.RevertToSnapshot(id)
}

func recordRollback(t *testing.T, out *bytes.Buffer) {
	t.Helper()
	s := rollbackDB(t)
	// Use the address with a separately retained dirty increment.
	a := common.Address{19: 3}
	slot := common.Hash{31: 5}
	tx1, tx2 := common.Hash{31: 1}, common.Hash{31: 2}
	row := func(actions string, rejected bool) {
		t.Helper()
		if s.Error() != nil {
			t.Fatal(s.Error())
		}
		var code int
		if b := s.GetCode(a); len(b) > 0 {
			if len(b) != 1 || b[0] == 0 {
				t.Fatal("unexpected code")
			}
			code = int(b[0])
		}
		pi := "none"
		if b, ok := s.Preimages()[slot]; ok {
			if len(b) != 1 {
				t.Fatal("unexpected preimage length")
			}
			pi = fmt.Sprintf("some %d", b[0])
		}
		addr, warm := s.SlotInAccessList(a, slot)
		fmt.Fprintf(out, "  ([%s],\n", actions)
		fmt.Fprintf(out, "   ⟨%t, %d, %s, %d, %d, %d,\n",
			rejected, s.nextRevisionId, rollbackRevisions(s), len(s.journal.entries), s.journal.dirties[a], len(s.journal.dirties))
		fmt.Fprintf(out, "    %t, %t, %s, %d, %d, %s, %s, %d, %s, %t, %t,\n",
			s.Exist(a), s.HasSelfDestructed(a), s.GetBalance(a).Dec(), s.GetNonce(a), code,
			s.GetState(a, slot).Big(), s.GetTransientState(a, slot).Big(), s.GetRefund(), pi, addr, warm)
		fmt.Fprintf(out, "    %d, %s, %s⟩),\n", s.logSize, rollbackLogs(s, tx1), rollbackLogs(s, tx2))
	}
	log := func(tx common.Hash, x byte) {
		s.SetTxContext(tx, 0)
		s.AddLog(&types.Log{Data: []byte{x}})
	}

	fmt.Fprintln(out, "def observed : List (List Action × Observation) := [")
	first := s.Snapshot()
	empty := s.Snapshot()
	s.RevertToSnapshot(empty)
	outer := s.Snapshot()
	row(".save, .save, .restore 1, .save", false)
	// There is now a gap in the live revision IDs at the same journal index.
	rollbackStale(t, s, empty)
	row(".restore 1", true)
	s.CreateAccount(a)
	s.SetBalance(a, uint256.NewInt(23))
	s.SetNonce(a, 7)
	s.SetState(a, slot, common.Hash{31: 37})
	s.SetState(a, slot, common.Hash{31: 37})
	s.SetCode(a, []byte{41})
	s.AddRefund(19)
	log(tx1, 17)
	row(".edit (.create 3), .edit (.balance 3 23), .edit (.nonce 3 7),\n"+
		"    .edit (.storage 3 5 37), .edit (.storage 3 5 37), .edit (.code 3 41),\n"+
		"    .edit (.refund 19), .edit (.log 1 17)", false)
	parent := s.Snapshot()
	s.AddSlotToAccessList(a, slot)
	s.AddSlotToAccessList(a, slot)
	s.SetTransientState(a, slot, common.Hash{31: 59})
	s.SetTransientState(a, slot, common.Hash{31: 59})
	s.AddPreimage(slot, []byte{61})
	s.AddPreimage(slot, []byte{62})
	s.SubRefund(3)
	log(tx1, 18)
	log(tx2, 21)
	row(".save, .edit (.address 3), .edit (.slot 3 5), .edit (.address 3), .edit (.slot 3 5),\n"+
		"    .edit (.transient 3 5 59), .edit (.transient 3 5 59),\n"+
		"    .edit (.preimage 5 61), .edit (.preimage 5 62), .edit (.refund 16),\n"+
		"    .edit (.log 1 18), .edit (.log 2 21)", false)
	inner := s.Snapshot()
	s.SetBalance(a, uint256.NewInt(42))
	s.SetNonce(a, 8)
	s.SetState(a, slot, common.Hash{31: 101})
	s.SetState(a, slot, common.Hash{31: 102})
	s.SetCode(a, []byte{43})
	s.SetTransientState(a, slot, common.Hash{31: 103})
	s.SelfDestruct(a)
	row(".save, .edit (.balance 3 42), .edit (.nonce 3 8),\n"+
		"    .edit (.storage 3 5 101), .edit (.storage 3 5 102), .edit (.code 3 43),\n"+
		"    .edit (.transient 3 5 103), .edit (.destruct 3)", false)
	s.Snapshot()
	s.CreateAccount(a)
	s.SetBalance(a, uint256.NewInt(99))
	s.getStateObject(a).touch()
	row(".save, .edit (.create 3), .edit (.balance 3 99), .edit (.touch 3), .explicitDirty 3", false)
	s.RevertToSnapshot(inner)
	row(".restore 4", false)
	rollbackStale(t, s, inner+1)
	row(".restore 5", true)
	s.RevertToSnapshot(parent)
	row(".restore 3", false)
	s.RevertToSnapshot(outer)
	row(".restore 2", false)
	s.RevertToSnapshot(first)
	row(".restore 0", false)
	s.Snapshot()
	s.clearJournalAndRefund()
	row(".save, .clearJournal", false)
	rollbackStale(t, s, 6)
	row(".restore 6", true)
	s.AddRefund(123)
	s.Snapshot()
	s.clearJournalAndRefund()
	row(".edit (.refund 123), .save, .clearJournal", false)
	rollbackStale(t, s, 7)
	row(".restore 7", true)
	fmt.Fprintln(out, "]")
}

func recordCommitRollback(t *testing.T, out *bytes.Buffer, config *triedb.Config) {
	t.Helper()
	disk := rawdb.NewMemoryDatabase()
	defer disk.Close()
	open := func(root common.Hash) *StateDB {
		t.Helper()
		st, err := New(root, NewDatabaseWithConfig(disk, config), nil)
		if err != nil {
			t.Fatal(err)
		}
		return st
	}
	commit := func(st *StateDB, height uint64) common.Hash {
		t.Helper()
		root, err := st.Commit(height, true)
		if err != nil {
			t.Fatal(err)
		}
		if err := st.db.TrieDB().Commit(root, false); err != nil {
			t.Fatal(err)
		}
		if err := st.db.TrieDB().Close(); err != nil {
			t.Fatal(err)
		}
		return root
	}
	s := open(types.EmptyRootHash)
	from := common.Address{19: 17}
	tx := common.Hash{31: 1}
	s.SetBalance(from, uint256.NewInt(1_000_000_000_000_000_000))
	s.SetNonce(from, 1)
	genesis := commit(s, 8)
	s = open(genesis)
	s.SetTxContext(tx, 0)
	s.AddLog(&types.Log{Data: []byte{31}})
	leafCount := func(kind ghosttree.Kind) *uint256.Int {
		word := s.GetState(ghosttree.TreeAccount(kind), ghosttree.Slot(ghosttree.SlotLeafCount))
		return new(uint256.Int).SetBytes32(word.Bytes())
	}
	row := func() common.Hash {
		t.Helper()
		in, paid := ghostpriv.Totals(s)
		var live, logs []string
		for _, r := range s.validRevisions {
			live = append(live, fmt.Sprint(r.id))
		}
		for _, l := range s.logs[tx] {
			if l.TxHash != tx {
				t.Fatal("unexpected receipt transaction")
			}
			logs = append(logs, fmt.Sprintf("(%d, %d)", l.Index, len(l.Data)))
		}
		fmt.Fprintf(out, "  ⟨%s, %s, %s, %s, %s, %d, %s, %d, %s⟩,\n",
			s.GetBalance(from).Dec(), in.Dec(), paid.Dec(), leafCount(ghosttree.Coin).Dec(), leafCount(ghosttree.Data).Dec(),
			s.logSize, rollbackList(logs), s.nextRevisionId, rollbackList(live))
		cp := s.Copy()
		root := cp.IntermediateRoot(true)
		if cp.Error() != nil || s.Error() != nil {
			t.Fatalf("state read: %v, copy: %v", s.Error(), cp.Error())
		}
		return root
	}
	var salt [ghostpriv.SaltSize]byte
	coin := &ghostpriv.Commit{F: common.Hash{31: 7}, Salt: &salt, Tag: ghosttree.LookupTag{1}, Value: uint256.NewInt(37)}
	data := &ghostpriv.DataCommit{F: common.Hash{31: 11}, Salt: &salt, Tag: ghosttree.LookupTag{2}}
	fmt.Fprintln(out, "\ndef observedCommits : List Funding := [")
	initial := row()
	outer := s.Snapshot()
	if err := ghostpriv.ApplyCommit(s, 9, from, coin); err != nil {
		t.Fatal(err)
	}
	before := row()
	inner := s.Snapshot()
	if err := ghostpriv.ApplyDataCommit(s, 9, from, data); err != nil {
		t.Fatal(err)
	}
	after := row()
	s.RevertToSnapshot(inner)
	if row() != before || initial == before || after == before {
		t.Fatal("nested data rollback must restore the coin state root")
	}
	if err := ghostpriv.ApplyDataCommit(s, 9, from, data); err != nil {
		t.Fatal(err)
	}
	if row() != after {
		t.Fatal("data retry must reproduce the state root")
	}
	s.RevertToSnapshot(outer)
	if row() != initial || initial != genesis {
		t.Fatal("outer rollback must restore the initial state root")
	}
	fmt.Fprintln(out, "]")

	// Go-only check beyond the Lean model. Reapply just the coin and open
	// fresh state and trie instances over the same in-memory backing store.
	if err := ghostpriv.ApplyCommit(s, 9, from, coin); err != nil {
		t.Fatal(err)
	}
	root := commit(s, 9)
	if root != before {
		t.Fatal("reapplying the coin changed the root")
	}
	s = open(root)
	defer s.db.TrieDB().Close()
	in, paid := ghostpriv.Totals(s)
	if !in.Eq(coin.Value) || !paid.IsZero() || !leafCount(ghosttree.Coin).Eq(uint256.NewInt(1)) ||
		!leafCount(ghosttree.Data).IsZero() || !s.GetBalance(from).Eq(uint256.NewInt(999999999999999963)) ||
		s.GetNonce(from) != 1 || s.Error() != nil {
		t.Fatal("unexpected state after reopening the coin-only root")
	}
}

func TestRollbackProjection(t *testing.T) {
	var out bytes.Buffer
	fmt.Fprintln(&out, "-- Generated by the StateDB overlay test.\nimport Observables\n\nnamespace Ghost.Rollback")
	fmt.Fprintln(&out)
	recordRollback(t, &out)
	var hashed, paths bytes.Buffer
	recordCommitRollback(t, &hashed, &triedb.Config{HashDB: &hashdb.Config{}})
	recordCommitRollback(t, &paths, &triedb.Config{PathDB: &pathdb.Config{}})
	if !bytes.Equal(hashed.Bytes(), paths.Bytes()) {
		t.Fatal("hash and path trie observations differ")
	}
	out.Write(hashed.Bytes())
	fmt.Fprintln(&out, "\nend Ghost.Rollback")
	if err := os.WriteFile(os.Getenv("GHOST_ROLLBACK_ROWS"), out.Bytes(), 0600); err != nil {
		t.Fatal(err)
	}
}
