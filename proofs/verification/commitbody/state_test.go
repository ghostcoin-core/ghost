// Call the native parser, the checkCommit gate at the actual gas boundary
// and application in a fresh, in-memory state. No keys, blocks or mining.
package core

import (
	"bytes"
	"errors"
	"math"
	"math/big"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/holiman/uint256"
)

type bodyObservation struct {
	Parser, State string
	Length        int
}

func checkBody(t *testing.T, r bodyRow) bodyObservation {
	t.Helper()
	f := common.BytesToHash(r.Fingerprint)
	encoded, err := ghostpriv.LookupCommitData(f, r.Salt, r.Note, r.Tag)
	if bytes.Equal(r.Tag, make([]byte, 16)) {
		if !errors.Is(err, ghostpriv.ErrCommitLookupTag) {
			t.Fatal("reserved lookup tag")
		}
	} else if err != nil || !bytes.Equal(encoded, r.Canonical) {
		t.Fatal("writer disagreement", err)
	}

	data := r.Kind == "dataV2"
	if data {
		_, err = ghostpriv.ParseDataCommit(r.Wire, r.value())
	} else {
		_, err = ghostpriv.ParseCommit(r.Wire, r.value())
	}
	result := bodyObservation{Parser: bodyVerdict(t, err)}
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	mem, err := state.New(types.EmptyRootHash, state.NewDatabase(db), nil)
	if err != nil {
		t.Fatal(err)
	}
	genesis := ghost.TestNetGenesis()
	from := common.Address{0x68}
	msg := &Message{From: from, To: r.destination(), Value: r.value(), Data: r.Wire, GasPrice: big.NewInt(0)}
	header := &types.Header{Number: big.NewInt(1), Difficulty: common.Big1, BaseFee: big.NewInt(5), GasLimit: 4_000_000, Time: genesis.Timestamp + 30}
	evm := vm.NewEVM(NewEVMBlockContext(header, nil, &common.Address{0x44}), NewEVMTxContext(msg), mem, genesis.Config, vm.Config{})
	transition := func() *StateTransition { return NewStateTransition(evm, msg, new(GasPool).AddGas(header.GasLimit)) }
	gas, err := msg.intrinsicGas(false, true, true, true)
	if err != nil || gas == 0 {
		t.Fatal("intrinsic gas", err)
	}
	st := transition()
	msg.GasLimit = gas - 1
	if !errors.Is(st.checkCommit(), ErrIntrinsicGas) || st.commit != nil || st.dataCommit != nil {
		t.Fatal("gas before parser")
	}
	msg.GasLimit = gas
	msg.ExtraIntrinsicGas = math.MaxUint64
	if !errors.Is(st.checkCommit(), ErrGasUintOverflow) || st.commit != nil || st.dataCommit != nil {
		t.Fatal("intrinsic error")
	}
	msg.ExtraIntrinsicGas = 0
	result.State = bodyVerdict(t, st.checkCommit())
	if result.State != result.Parser {
		t.Fatal("state gate disagrees")
	}
	if result.Parser != "ok" {
		if st.commit != nil || st.dataCommit != nil {
			t.Fatal("assigned after refusal")
		}
		return result
	}

	var leaf common.Hash
	amount := uint256.MustFromBig(r.value())
	var apply func() error
	kind := ghosttree.Coin
	var word []byte
	matches := func(got common.Hash, salt *[ghostpriv.SaltSize]byte, note [ghostpriv.NoteSize]byte, tag ghosttree.LookupTag) bool {
		return got == f && salt != nil && bytes.Equal(salt[:], r.Salt) && bytes.Equal(note[:], r.Note) && bytes.Equal(tag[:], r.Tag)
	}
	if data {
		c := st.dataCommit
		if c == nil || st.commit != nil || !matches(c.F, c.Salt, c.Note, c.Tag) || !amount.Eq(ghostpriv.DataReserve) {
			t.Fatal("data fields")
		}
		leaf = c.Commitment()
		kind = ghosttree.Data
		apply = func() error { return ghostpriv.ApplyDataCommit(mem, 1, from, c) }
	} else {
		c := st.commit
		if c == nil || st.dataCommit != nil || !matches(c.F, c.Salt, c.Note, c.Tag) || !c.Value.Eq(amount) {
			t.Fatal("coin fields")
		}
		leaf = c.Commitment()
		word = r.value().FillBytes(make([]byte, 32))
		apply = func() error { return ghostpriv.ApplyCommit(mem, 1, from, c) }
	}
	if !errors.Is(apply(), ghostpriv.ErrCommitFunds) || len(mem.Logs()) != 0 {
		t.Fatal("empty account")
	}
	mem.SetBalance(from, new(uint256.Int).Add(amount, uint256.NewInt(9)))
	if err := apply(); err != nil {
		t.Fatal("apply", err)
	}
	in, out := ghostpriv.Totals(mem)
	if !in.Eq(amount) || !out.IsZero() || !mem.GetBalance(from).Eq(uint256.NewInt(9)) {
		t.Fatal("balance operands")
	}
	tag, ok, err := ghosttree.LookupEntry(mem, kind, 0)
	if !ok || err != nil || !bytes.Equal(tag[:], r.Tag) {
		t.Fatal("lookup tag", err)
	}
	logs := mem.Logs()
	want := bytes.Join([][]byte{make([]byte, 8), leaf[:], word, r.Note, r.Salt}, nil)
	if len(logs) != 1 || !bytes.Equal(logs[0].Data, want) || logs[0].BlockNumber != 1 {
		t.Fatal("receipt payload")
	}
	records, err := ghostpriv.HistoryRecords(types.Receipts{{Logs: logs}})
	if err != nil || len(records) != 1 {
		t.Fatal("history", err)
	}
	rec := records[0]
	if rec.Kind != kind || rec.TreeIndex != 0 || rec.Position != 0 || rec.Leaf != leaf ||
		rec.Salt == nil || !bytes.Equal(rec.Salt[:], r.Salt) || !bytes.Equal(rec.Note[:], r.Note) {
		t.Fatal("history fields")
	}
	result.Length = len(logs[0].Data)
	return result
}

func TestCommitBody(t *testing.T) {
	var results []bodyObservation
	for _, r := range bodyInputs(t) {
		results = append(results, checkBody(t, r))
	}
	bodyResult(t, "state", results)
}
