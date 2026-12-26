// Compare the selected helpers with arithmetic on mathematical amounts.
// Use real journals for every row, including the two-stage updates.
package ghostpriv

import (
	"bytes"
	"errors"
	"fmt"
	"math"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/ethdb"
	"github.com/ethereum/go-ethereum/ethdb/pebble"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/holiman/uint256"
)

type totalTrace struct {
	*state.StateDB
	creates, nonces, writes int
}

func (s *totalTrace) CreateAccount(addr common.Address) {
	s.creates++
	s.StateDB.CreateAccount(addr)
}

func (s *totalTrace) SetNonce(addr common.Address, n uint64) {
	s.nonces++
	s.StateDB.SetNonce(addr, n)
}

func (s *totalTrace) SetState(addr common.Address, key, v common.Hash) {
	if addr == ghost.PrivTotalsAccount {
		s.writes++
	}
	s.StateDB.SetState(addr, key, v)
}

func totalMust(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}

func totalSlot(slot uint64) common.Hash {
	return common.BigToHash(new(big.Int).SetUint64(slot))
}

// Read raw storage independently of the helpers. Check visible and
// hidden counters, the nonce, and an unrelated storage key.
func totalView(t *testing.T, st *state.StateDB, want [3]*big.Int, present bool, nonce uint64, other common.Hash) string {
	t.Helper()
	addr := ghost.PrivTotalsAccount
	if st.Exist(addr) != present || st.GetNonce(addr) != nonce ||
		st.GetState(addr, totalSlot(11)) != other {
		t.Fatal("changed account or unrelated key")
	}
	a, b := Totals(st)
	got := [3]*uint256.Int{a, b, TotalEscrow(st)}
	for i, n := range want {
		key := totalSlot(uint64(i))
		if ghosttree.Slot(uint64(i)) != key ||
			st.GetState(addr, key) != common.BigToHash(n) || got[i].ToBig().Cmp(n) != 0 {
			t.Fatalf("slot %d: want %v, read %v", i, n, got[i])
		}
	}
	visible := "none"
	result, err := Hidden(st)
	if want[1].Cmp(want[0]) > 0 {
		if result != nil || !errors.Is(err, ErrTotals) {
			t.Fatal("hidden overdraw")
		}
	} else {
		totalMust(t, err)
		diff := new(big.Int).Sub(want[0], want[1])
		if result.ToBig().Cmp(diff) != 0 {
			t.Fatal("hidden amount")
		}
		visible = "some " + result.Dec()
	}
	account := "none"
	if present {
		account = fmt.Sprintf("some %d", nonce)
	}
	return fmt.Sprintf("⟨%s, ⟨%s,%s,%s⟩, %s⟩", account, a.Dec(), b.Dec(), got[2].Dec(), visible)
}

func totalTrial(t *testing.T, db state.Database, op int, cur, amount *big.Int,
	present bool, nonce uint64, output *strings.Builder) {
	t.Helper()
	st, err := state.New(types.EmptyRootHash, db, nil)
	totalMust(t, err)
	addr := ghost.PrivTotalsAccount
	index := []uint64{SlotTotalIn, SlotTotalOut, SlotTotalEscrow, SlotTotalEscrow}[op]
	old := [3]*big.Int{big.NewInt(0), big.NewInt(0), big.NewInt(0)}
	var other common.Hash
	if present {
		old = [3]*big.Int{big.NewInt(97), big.NewInt(31), big.NewInt(13)}
		old[index] = cur
		st.SetNonce(addr, nonce)
		for i, n := range old {
			st.SetState(addr, totalSlot(uint64(i)), common.BigToHash(n))
		}
		other = common.Hash{0x64, 0x28}
		st.SetState(addr, totalSlot(11), other)
	}
	before := totalView(t, st, old, present, nonce, other)
	snap := st.Snapshot()
	tr := &totalTrace{StateDB: st}
	argument := new(uint256.Int).SetBytes(amount.Bytes())
	next := new(big.Int)
	if op == 3 {
		next.Sub(cur, amount)
		err = subTotal(tr, index, argument)
	} else {
		next.Add(cur, amount)
		err = addTotal(tr, index, argument)
	}
	accept := next.Sign() >= 0 && next.BitLen() <= 256
	if err != nil && !errors.Is(err, ErrTotals) {
		t.Fatal(err)
	}
	if (err == nil) != accept || argument.ToBig().Cmp(amount) != 0 {
		t.Fatalf("op %d, current %v, amount %v: %v", op, cur, amount, err)
	}
	final, exists, number := old, present, nonce
	var counts [3]int
	if accept {
		final[index], exists, counts[2] = next, true, 1
		if op != 3 {
			if !present {
				counts[0] = 1
			}
			if nonce == 0 {
				number, counts[1] = 1, 1
			}
		}
	}
	if [3]int{tr.creates, tr.nonces, tr.writes} != counts {
		t.Fatal("wrong write count")
	}
	after := totalView(t, st, final, exists, number, other)
	if output != nil {
		name := []string{"credit", "release", "lock", "take"}[op]
		fmt.Fprintf(output, "  ⟨%s, .%s (words %s), %t,\n    %s⟩,\n", before, name, amount, accept, after)
	}
	st.RevertToSnapshot(snap)
	if totalView(t, st, old, present, nonce, other) != before {
		t.Fatal("rollback")
	}
}

// First write succeeds and the second fails. Check the entire copied
// state root as well as the affected storage and log count.
func totalRollback(t *testing.T, db state.Database) {
	st, err := state.New(types.EmptyRootHash, db, nil)
	totalMust(t, err)
	addr, marker, policy := ghost.PrivTotalsAccount, common.Hash{11}, common.Address{9}
	maximum := common.BigToHash(new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 256), big.NewInt(1)))
	st.SetNonce(addr, 7)
	st.SetState(addr, totalSlot(0), maximum)
	st.SetState(addr, totalSlot(2), maximum)
	entry := &EscrowSlot{Policy: policy, Out: uint256.NewInt(5), Height: 1}
	same := func(run func(StateDB) error) {
		t.Helper()
		root, logs := st.Copy().IntermediateRoot(true), len(st.Logs())
		tr := &totalTrace{StateDB: st}
		if err := run(tr); !errors.Is(err, ErrTotals) || tr.writes != 1 {
			t.Fatalf("expected second counter to fail after one write, got %v and %d writes", err, tr.writes)
		}
		if st.Copy().IntermediateRoot(true) != root || len(st.Logs()) != logs {
			t.Fatal("partial effects survived rollback")
		}
	}
	same(func(tr StateDB) error { return OpenEscrowSlot(tr, marker, entry) })
	if _, ok := ReadEscrowSlot(st, marker); ok {
		t.Fatal("failed opening created a slot")
	}
	st.SetState(addr, totalSlot(2), common.Hash{})
	totalMust(t, OpenEscrowSlot(st, marker, entry))
	same(func(tr StateDB) error {
		return RecommitEscrowSlot(tr, 2, policy, marker, common.Hash{9}, [SaltSize]byte{7},
			uint256.NewInt(1), [NoteSize]byte{})
	})
	if slot, ok := ReadEscrowSlot(st, marker); !ok || slot.Remaining.Uint64() != 5 ||
		!slot.Recommitted.IsZero() || !slot.Balanced() {
		t.Fatal("changed open slot")
	}
	totalView(t, st, [3]*big.Int{maximum.Big(), big.NewInt(5), big.NewInt(5)}, true, 7, common.Hash{})
}

func totalReopen(t *testing.T) {
	path := t.TempDir()
	open := func() (ethdb.Database, state.Database) {
		disk, err := pebble.New(path, 16, 16, "", false, false)
		totalMust(t, err)
		store := rawdb.NewDatabase(disk)
		return store, state.NewDatabase(store)
	}
	closeDB := func(store ethdb.Database, db state.Database) {
		totalMust(t, db.TrieDB().Close())
		totalMust(t, store.Close())
	}
	store, db := open()
	st, err := state.New(types.EmptyRootHash, db, nil)
	totalMust(t, err)
	zero := big.NewInt(0)
	initial := [3]*big.Int{zero, zero, zero}
	totalMust(t, subTotal(st, SlotTotalEscrow, uint256.NewInt(0)))
	st.Finalise(true)
	totalView(t, st, initial, false, 0, common.Hash{})
	totalMust(t, addTotal(st, SlotTotalIn, uint256.NewInt(0)))
	st.Finalise(true)
	totalView(t, st, initial, true, 1, common.Hash{})
	n := new(big.Int).Lsh(big.NewInt(1), 192)
	almost := new(big.Int).Sub(n, big.NewInt(1))
	totalMust(t, addTotal(st, SlotTotalIn, new(uint256.Int).SetBytes(almost.Bytes())))
	totalMust(t, addTotal(st, SlotTotalIn, uint256.NewInt(1)))
	totalMust(t, addTotal(st, SlotTotalOut, uint256.NewInt(7)))
	totalMust(t, addTotal(st, SlotTotalEscrow, new(uint256.Int).SetBytes(n.Bytes())))
	totalMust(t, subTotal(st, SlotTotalEscrow, uint256.NewInt(1)))
	want := [3]*big.Int{n, big.NewInt(7), almost}
	before := totalView(t, st, want, true, 1, common.Hash{})
	root, err := st.Commit(1, true)
	totalMust(t, err)
	totalMust(t, db.TrieDB().Commit(root, false))
	closeDB(store, db)
	store, db = open()
	defer closeDB(store, db)
	st, err = state.New(root, db, nil)
	totalMust(t, err)
	if before != totalView(t, st, want, true, 1, common.Hash{}) {
		t.Fatal("changed on reopen")
	}
}

// Check every single-bit position, adjacent lengths, and both edges of the
// 96-bit range against a big-endian integer independent of the counter code.
func totalAmountWords(t *testing.T) {
	count := 0
	check := func(input []byte) {
		t.Helper()
		count++
		original := bytes.Clone(input)
		want := new(big.Int).SetBytes(original)
		v, err := readAmount(input)
		if !bytes.Equal(input, original) {
			t.Fatal("amount input changed")
		}
		if len(input) != 32 || want.BitLen() > 96 {
			if v != nil || !errors.Is(err, ErrAmountRange) {
				t.Fatalf("expected range error for %x: %v, %v", input, v, err)
			}
			return
		}
		if err != nil || v == nil || v.ToBig().Cmp(want) != 0 || !bytes.Equal(amountWord(v), original) {
			t.Fatalf("amount %x: %v, %v", input, v, err)
		}
	}
	for size := 0; size <= 64; size++ {
		check(make([]byte, size))
	}
	for bit := 0; bit < 256; bit++ {
		check(new(big.Int).Lsh(big.NewInt(1), uint(bit)).FillBytes(make([]byte, 32)))
	}
	edge := new(big.Int).Lsh(big.NewInt(1), 96)
	for delta := int64(-2); delta <= 2; delta++ {
		check(new(big.Int).Add(edge, big.NewInt(delta)).FillBytes(make([]byte, 32)))
	}
	t.Logf("matched %d amount words", count)
}

// Replay the amount-only suffix from an accepted policy reveal. The fee
// counter update below corresponds to the posting after OpenEscrowSlot.
// The debit helpers receive the already-checked caller arguments.
func totalPolicyRows(t *testing.T, db state.Database) string {
	st, err := state.New(types.EmptyRootHash, db, nil)
	totalMust(t, err)
	policy := common.Address{1}
	dest := common.Address{2}
	marker := common.Hash{31: 3}
	x := &EscrowSlot{
		Policy: policy, Out: uint256.NewInt(60), Height: 1, Timestamp: 2,
		ParamsHash: common.Hash{31: 4}, ActionTag: common.Hash{31: 5},
		ActionSalt: common.Hash{31: 6}, Instr: common.Hash{31: 7},
	}
	var rows []string
	capture := func() string {
		s, ok := ReadEscrowSlot(st, marker)
		if !ok || !s.Balanced() {
			t.Fatal("missing or unbalanced slot")
		}
		in, out := Totals(st)
		held := TotalEscrow(st)
		hidden, err := Hidden(st)
		totalMust(t, err)
		var words []string
		for i := 0; i < EscrowSlotWords; i++ {
			raw := st.GetState(ghost.EscrowAccount, EscrowSlotKey(marker, byte(i)))
			words = append(words, raw.Big().String())
		}
		return fmt.Sprintf("  (⟨%t, %d, %s, %s, %s, %s, %s, %s⟩, ⟨%s, %s, %s⟩, %s, %s,\n    ⟨%s⟩)",
			s.Open, s.ActionNonce, s.Remaining, s.Out, s.Paid, s.Recommitted,
			s.ActionDebits, s.Forfeited, in, out, held, hidden, st.GetBalance(dest), strings.Join(words, ", "))
	}
	step := func(err error) {
		totalMust(t, err)
		st.Finalise(true)
		rows = append(rows, capture())
	}
	totalMust(t, addTotal(st, SlotTotalIn, uint256.NewInt(100)))
	totalMust(t, OpenEscrowSlot(st, marker, x))
	step(addTotal(st, SlotTotalOut, uint256.NewInt(7)))
	step(PayEscrowSlot(st, 2, policy, marker, dest, uint256.NewInt(13)))
	step(RecommitEscrowSlot(st, 3, policy, marker, common.Hash{31: 8}, [SaltSize]byte{9},
		uint256.NewInt(17), [NoteSize]byte{}))
	step(DebitEscrowSlot(st, 4, policy, marker, uint256.NewInt(0)))
	step(DebitEscrowSlot(st, 5, policy, marker, uint256.NewInt(11)))
	step(CloseEscrowSlot(st, 6, policy, marker))
	last := rows[len(rows)-1]
	root, err := st.Commit(6, true)
	totalMust(t, err)
	totalMust(t, db.TrieDB().Commit(root, false))
	st, err = state.New(root, db, nil)
	totalMust(t, err)
	if capture() != last {
		t.Fatal("reloaded policy counters changed")
	}
	if err := OpenEscrowSlot(st, marker, x); !errors.Is(err, ErrEscrowSlotExists) || capture() != last {
		t.Fatal("closed slot reopened or changed")
	}
	t.Logf("matched %d policy observations through reload", len(rows))
	return "\n\ndef policyRows : List (CodeProofs.Go.GoEscrowSlot × Escrow.Book × Nat × Nat × Escrow.Words) := [\n" +
		strings.Join(rows, ",\n") + "\n]"
}

func TestTotalWords(t *testing.T) {
	totalAmountWords(t)
	store := rawdb.NewMemoryDatabase()
	defer store.Close()
	db := state.NewDatabase(store)
	defer db.TrieDB().Close()
	values := []*big.Int{big.NewInt(0), big.NewInt(1)}
	for _, bit := range []uint{64, 128, 192, 255} {
		n := new(big.Int).Lsh(big.NewInt(1), bit)
		for _, d := range []int64{-1, 0, 1} {
			values = append(values, new(big.Int).Add(n, big.NewInt(d)))
		}
	}
	limit := new(big.Int).Lsh(big.NewInt(1), 256)
	for _, d := range []int64{2, 1} {
		values = append(values, new(big.Int).Sub(limit, big.NewInt(d)))
	}
	var out strings.Builder
	out.WriteString("import TotalSamples\nimport ExtractedGo\n\nnamespace Ghost.TotalWords\n\ndef recorded : List Sample := [\n")
	for op := 0; op < 4; op++ {
		for _, v := range values[:2] {
			totalTrial(t, db, op, values[0], v, false, 0, &out)
		}
		for i, x := range values {
			for j, y := range values {
				var record *strings.Builder
				if j == 1 && (i < 2 || i == 2 || i == 3 || i == 5 || i == 6 || i == 8 || i == 9 || i == 15) ||
					i == 15 && j == 15 || i == 0 && j == 15 {
					record = &out
				}
				nonce := []uint64{0, 1, 7, math.MaxUint64}[(i+j)%4]
				totalTrial(t, db, op, x, y, true, nonce, record)
			}
		}
	}
	totalRollback(t, db)
	totalReopen(t)
	data := strings.TrimSuffix(out.String(), ",\n") + "\n]" + totalPolicyRows(t, db) + "\n\nend Ghost.TotalWords\n"
	totalMust(t, os.WriteFile(os.Getenv("GHOST_TOTAL_ROWS"), []byte(data), 0600))
	t.Logf("matched %d counter calls, two multi-write rollbacks and disk reopen", 4*(2+len(values)*len(values)))
}
