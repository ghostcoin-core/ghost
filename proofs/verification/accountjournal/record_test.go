// Test overlay in core/state. Exercise unexported journal entries and the
// actual account and storage maps on in-memory hash and path backends.
package state

import (
	"bytes"
	"fmt"
	"math"
	"os"
	"sort"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/triedb"
	"github.com/ethereum/go-ethereum/triedb/hashdb"
	"github.com/ethereum/go-ethereum/triedb/pathdb"
	"github.com/holiman/uint256"
)

type accountLabels map[string]int

func (m accountLabels) id(key string) int {
	if n, ok := m[key]; ok {
		return n
	}
	m[key] = len(m) + 1
	return m[key]
}

func (m accountLabels) data(b []byte) string {
	if b == nil {
		return "none"
	}
	return fmt.Sprintf("some %d", m.id(fmt.Sprintf("bytes %x", b)))
}

func (m accountLabels) account(v *types.StateAccount) string {
	if v == nil {
		return "none"
	}
	return m.data(types.SlimAccountRLP(*v))
}

func (m accountLabels) storage(slots map[common.Hash][]byte) string {
	if slots == nil {
		return "none"
	}
	var keys []string
	for key, val := range slots {
		keys = append(keys, fmt.Sprintf("%x=%x", key[:], val))
	}
	sort.Strings(keys)
	return fmt.Sprintf("some %d", m.id("slots "+strings.Join(keys, ",")))
}

func originLabel(present bool, value string) string {
	if !present {
		return "none"
	}
	return "some (" + value + ")"
}

func (m accountLabels) object(o *stateObject) string {
	var code int
	if !bytes.Equal(o.data.CodeHash, types.EmptyCodeHash.Bytes()) {
		code = m.id(fmt.Sprintf("code %x", o.data.CodeHash))
	}
	return fmt.Sprintf("⟨%s,%d,%d,%t,%t,%t,%s⟩", o.data.Balance.ToBig(), o.data.Nonce, code, o.selfDestructed, o.created, o.deleted, m.account(o.origin))
}

func (m accountLabels) cache(acct []byte, slots map[common.Hash][]byte, exists bool, prev []byte, old map[common.Hash][]byte) string {
	return fmt.Sprintf("⟨%s,%s,%s,%s⟩", m.data(acct), m.storage(slots), originLabel(exists, m.data(prev)), m.storage(old))
}

func (m accountLabels) row(t *testing.T, s *StateDB, a common.Address) string {
	t.Helper()
	obj := s.stateObjects[a]
	pending, dirty := false, false
	_, pending = s.stateObjectsPending[a]
	_, dirty = s.stateObjectsDirty[a]
	marker, marked := s.stateObjectsDestruct[a]
	if obj == nil {
		if pending || dirty || marked || s.Exist(a) || !s.GetBalance(a).IsZero() {
			t.Fatal("absent object with retained metadata")
		}
		return ""
	}
	if obj.deleted {
		if s.Exist(a) || !s.GetBalance(a).IsZero() || s.GetNonce(a) != 0 {
			t.Fatal("deleted object remained live")
		}
	} else if !s.Exist(a) || !s.GetBalance(a).Eq(obj.data.Balance) || s.GetNonce(a) != obj.data.Nonce ||
		s.HasSelfDestructed(a) != obj.selfDestructed || s.Empty(a) != obj.empty() {
		t.Fatal("account getter mismatch")
	}
	prev, exists := s.accountsOrigin[a]
	return fmt.Sprintf("⟨%s,%s,%s,%t,%t⟩", m.object(obj), originLabel(marked, m.account(marker)),
		m.cache(s.accounts[obj.addrHash], s.storages[obj.addrHash], exists, prev, s.storagesOrigin[a]), pending, dirty)
}

func (m accountLabels) last(s *StateDB) string {
	if len(s.journal.entries) == 0 {
		return "none"
	}
	switch x := s.journal.entries[len(s.journal.entries)-1].(type) {
	case createObjectChange:
		return fmt.Sprintf("some (.create %d)", x.account[19])
	case resetObjectChange:
		return fmt.Sprintf("some (.reset %d %s %t %s)", x.account[19], m.object(x.prev), x.prevdestruct,
			m.cache(x.prevAccount, x.prevStorage, x.prevAccountOriginExist, x.prevAccountOrigin, x.prevStorageOrigin))
	case balanceChange:
		return fmt.Sprintf("some (.balance %d %s)", x.account[19], x.prev.ToBig())
	case nonceChange:
		return fmt.Sprintf("some (.nonce %d %d)", x.account[19], x.prev)
	case selfDestructChange:
		return fmt.Sprintf("some (.destruct %d %t %s)", x.account[19], x.prev, x.prevbalance.ToBig())
	case touchChange:
		return fmt.Sprintf("some (.touch %d)", x.account[19])
	case refundChange:
		return fmt.Sprintf("some (.refund %d)", x.prev)
	default:
		panic(fmt.Sprintf("unexpected entry %T", x))
	}
}

type accountOp struct {
	kind    string
	account byte
	arg     uint64
}

func accountRevert(t *testing.T, s *StateDB, id int) (ok bool) {
	t.Helper()
	defer func() {
		if p := recover(); p != nil && fmt.Sprint(p) != fmt.Sprintf("revision id %d cannot be reverted", id) {
			t.Fatalf("unexpected revert result: %v", p)
		}
	}()
	s.RevertToSnapshot(id)
	return true
}

func (x accountOp) apply(t *testing.T, s *StateDB) (string, bool) {
	t.Helper()
	a := common.Address{19: x.account}
	n := uint256.NewInt(x.arg)
	op := x.kind
	switch op {
	case "save":
		next := s.nextRevisionId
		if s.Snapshot() != next {
			t.Fatal("wrong saved revision")
		}
		return ".save", true
	case "restore":
		return fmt.Sprintf(".restore %d", x.arg), accountRevert(t, s, int(x.arg))
	case "finalise":
		s.Finalise(x.arg == 1)
		return fmt.Sprintf(".finalise %t", x.arg == 1), true
	case "make":
		s.CreateAccount(a)
	case "destruct":
		s.SelfDestruct(a)
	case "restricted":
		s.Selfdestruct6780(a)
	case "refund":
		s.AddRefund(x.arg)
		return fmt.Sprintf(".write (.refund %d)", x.arg), true
	case "nonce":
		s.SetNonce(a, x.arg)
	case "set":
		s.SetBalance(a, n)
	case "add":
		s.AddBalance(a, n)
	case "sub":
		s.SubBalance(a, n)
	case "max":
		op = "set"
		n.SetAllOne()
		s.SetBalance(a, n)
	default:
		t.Fatal("unknown account operation")
	}
	if op == "make" || op == "destruct" || op == "restricted" {
		return fmt.Sprintf(".write (.%s %d)", op, x.account), true
	}
	return fmt.Sprintf(".write (.%s %d %s)", op, x.account, n.ToBig()), true
}

func journalList(items []string) string { return "[" + strings.Join(items, ",") + "]" }

func (m accountLabels) sample(t *testing.T, s *StateDB, watch []byte, ok bool) string {
	t.Helper()
	var rows, positions []string
	for _, id := range watch {
		a := common.Address{19: id}
		row := m.row(t, s, a)
		if row == "" {
			row = "none"
		} else {
			row = "some " + row
		}
		count, present := s.journal.dirties[a]
		if present && count <= 0 {
			t.Fatal("empty or negative dirty count")
		}
		rows = append(rows, fmt.Sprintf("(%s,%d)", row, count))
	}
	for _, r := range s.validRevisions {
		positions = append(positions, fmt.Sprintf("(%d,%d)", r.id, r.journalIndex))
	}
	if s.Error() != nil {
		t.Fatal(s.Error())
	}
	return fmt.Sprintf("⟨%t,%s,%d,%s,%d,%s,%d⟩", ok, journalList(rows), len(s.journal.entries),
		m.last(s), s.GetRefund(), journalList(positions), s.nextRevisionId)
}

type accountCase struct {
	name     string
	watch    []byte
	cached   bool
	commands []accountOp
}

func accountCases() []accountCase {
	return []accountCase{
		{"repeated touches and equal snapshot indices", []byte{3, 30, 31}, false, []accountOp{
			{"save", 0, 0}, {"add", 3, 0}, {"add", 3, 0}, {"save", 0, 0}, {"save", 0, 0}, {"add", 30, 0}, {"sub", 31, 0},
			{"add", 3, 0}, {"restore", 0, 1}, {"restore", 0, 2}, {"restore", 0, 0}, {"save", 0, 0}, {"finalise", 0, 1},
			{"restore", 0, 3}, {"add", 30, 0}, {"finalise", 0, 1}, {"save", 0, 0}, {"add", 30, 7}, {"restore", 0, 4},
		}},
		{"live resets and origin caches", []byte{9, 10}, true, []accountOp{
			{"save", 0, 0}, {"restricted", 9, 0}, {"make", 9, 0}, {"sub", 9, 7}, {"make", 10, 0}, {"save", 0, 0},
			{"make", 9, 0}, {"nonce", 9, 9}, {"restricted", 9, 0}, {"make", 9, 0}, {"add", 9, 8}, {"destruct", 10, 0},
			{"make", 10, 0}, {"restore", 0, 1}, {"set", 10, 0}, {"restore", 0, 0},
		}},
		{"tombstone and resurrection", []byte{9, 10}, true, []accountOp{
			{"destruct", 9, 0}, {"add", 9, 42}, {"save", 0, 0}, {"finalise", 0, 0}, {"restore", 0, 0}, {"save", 0, 0},
			{"make", 9, 0}, {"restricted", 9, 0}, {"restore", 0, 1}, {"save", 0, 0}, {"sub", 9, 0}, {"nonce", 9, 17},
			{"restore", 0, 2}, {"set", 9, 52}, {"finalise", 0, 0}, {"restricted", 9, 0},
		}},
		{"word boundaries and nonce", []byte{22}, false, []accountOp{
			{"save", 0, 0}, {"max", 22, 0}, {"add", 22, 1}, {"nonce", 22, math.MaxUint64}, {"add", 22, 0},
			{"refund", 0, math.MaxUint64}, {"refund", 0, 1}, {"sub", 22, 1}, {"restore", 0, 0}, {"restore", 0, 0},
		}},
		{"destruction before and after creation", []byte{41, 42}, false, []accountOp{
			{"destruct", 41, 0}, {"restricted", 41, 0}, {"save", 0, 0}, {"nonce", 41, 8}, {"add", 41, 0},
			{"set", 42, 7}, {"save", 0, 0}, {"destruct", 42, 0}, {"destruct", 42, 0}, {"refund", 0, 9},
			{"make", 42, 0}, {"nonce", 42, 6}, {"restore", 0, 1}, {"restore", 0, 0},
		}},
	}
}
func recordAccountCase(t *testing.T, x accountCase, config *triedb.Config) string {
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
	flush := func(s *StateDB, height uint64) common.Hash {
		t.Helper()
		root, err := s.Commit(height, false)
		if err != nil {
			t.Fatal(err)
		}
		if err := s.db.TrieDB().Commit(root, false); err != nil {
			t.Fatal(err)
		}
		if err := s.db.TrieDB().Close(); err != nil {
			t.Fatal(err)
		}
		return root
	}
	s := open(types.EmptyRootHash)
	a, b := common.Address{19: 9}, common.Address{19: 10}
	key := common.Hash{31: 1}
	var start common.Hash
	if x.cached {
		s.SetBalance(a, uint256.NewInt(132))
		s.SetNonce(a, 2)
		s.SetCode(a, []byte{0x60, 0})
		s.SetState(a, key, common.Hash{31: 5})
		s = open(flush(s, 1))
		s.SetBalance(a, uint256.NewInt(117))
		s.SetState(a, key, common.Hash{31: 6})
		s.SetBalance(b, uint256.NewInt(62))
		s.SetState(b, key, common.Hash{31: 9})
		start = s.IntermediateRoot(false)
		if s.accountsOrigin[a] == nil {
			t.Fatal("missing original account value")
		}
		if value, present := s.accountsOrigin[b]; !present || value != nil {
			t.Fatal("missing nil account origin")
		}
		for _, addr := range []common.Address{a, b} {
			hash := s.stateObjects[addr].addrHash
			if s.accounts[hash] == nil || s.storages[hash] == nil || s.storagesOrigin[addr] == nil {
				t.Fatal("incomplete cache fixture")
			}
		}
	}
	if s.nextRevisionId != 0 || len(s.journal.entries) != 0 || len(s.validRevisions) != 0 || len(s.journal.dirties) != 0 {
		t.Fatal("bad initial journal")
	}
	labels := accountLabels{}
	var watched, initial, steps []string
	for _, id := range x.watch {
		watched = append(watched, fmt.Sprint(id))
		if row := labels.row(t, s, common.Address{19: id}); row != "" {
			initial = append(initial, fmt.Sprintf("(%d,%s)", id, row))
		}
	}
	for _, cmd := range x.commands {
		op, ok := cmd.apply(t, s)
		steps = append(steps, fmt.Sprintf("    (%s,%s)", op, labels.sample(t, s, x.watch, ok)))
	}
	if x.cached {
		root := flush(s, 2)
		s = open(root)
		if s.GetState(b, key) != (common.Hash{31: 9}) || s.GetBalance(b).Uint64() != 62 {
			t.Fatal("unrelated account did not survive reopen")
		}
		if x.name == "live resets and origin caches" {
			if root != start || s.GetState(a, key) != (common.Hash{31: 6}) || s.GetBalance(a).Uint64() != 117 || s.GetNonce(a) != 2 ||
				!bytes.Equal(s.GetCode(a), []byte{0x60, 0}) {
				t.Fatal("pre-reset account not restored")
			}
		} else if s.GetState(a, key) != (common.Hash{}) || s.GetBalance(a).Uint64() != 52 || s.GetNonce(a) != 0 || len(s.GetCode(a)) != 0 {
			t.Fatal("unexpected recreated account")
		}
	}
	if err := s.db.TrieDB().Close(); err != nil {
		t.Fatal(err)
	}
	return fmt.Sprintf("  -- %s\n  ⟨%s,%s,[\n%s]⟩", x.name, journalList(watched), journalList(initial), strings.Join(steps, ",\n"))
}

func TestAccountJournalStates(t *testing.T) {
	var rows []string
	for _, x := range accountCases() {
		t.Run(x.name, func(t *testing.T) {
			hash := recordAccountCase(t, x, &triedb.Config{HashDB: &hashdb.Config{}})
			path := recordAccountCase(t, x, &triedb.Config{PathDB: &pathdb.Config{}})
			if hash != path {
				t.Fatal("different account traces by backend")
			}
			rows = append(rows, hash)
		})
	}
	code := "-- Generated with the compiled StateDB on both trie backends.\nimport AccountTrials\n\nnamespace Ghost.AccountJournal\n\ndef observed : List Trial := [\n" +
		strings.Join(rows, ",\n") + "\n]\n\nend Ghost.AccountJournal\n"
	if err := os.WriteFile(os.Getenv("GHOST_ACCOUNT_ROWS"), []byte(code), 0600); err != nil {
		t.Fatal(err)
	}
}
