// Overlay in core. Observe calls made by the real StateTransition and EVM
// against the concrete StateDB, including an enclosing caller's rollback.
package core

import (
	"errors"
	"fmt"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/holiman/uint256"
)

type paymentWatch struct {
	*state.StateDB
	st            *StateTransition
	parties       [3]common.Address
	rows, extra   []string
	left, counter uint64
	snapshots     []int
	measured      bool
}

func (s *paymentWatch) id(a common.Address) int {
	for i, p := range s.parties {
		if a == p {
			return 101 + i
		}
	}
	panic("unexpected payment account")
}

func (s *paymentWatch) seed() string {
	var initial []string
	for i, a := range s.parties {
		if !s.Exist(a) {
			continue
		}
		hasCode := 0
		if len(s.GetCode(a)) != 0 {
			hasCode = 1
		}
		initial = append(initial, fmt.Sprintf("(%d,{obj := {balance := %s,nonce := %d,code := %d}})",
			101+i, s.GetBalance(a).ToBig(), s.GetNonce(a), hasCode))
	}
	return "[" + strings.Join(initial, ",") + "]"
}

func (s *paymentWatch) visible() string {
	var rows []string
	for _, a := range s.parties {
		if !s.Exist(a) {
			rows = append(rows, "none")
			continue
		}
		rows = append(rows, fmt.Sprintf("some (%s,%d)", s.GetBalance(a).ToBig(), s.GetNonce(a)))
	}
	return fmt.Sprintf("⟨[%s],%d⟩", strings.Join(rows, ","), s.StateDB.GetRefund())
}

func (s *paymentWatch) record(op string) {
	s.rows = append(s.rows, fmt.Sprintf("    (%s,%s)", op, s.visible()))
}

func (s *paymentWatch) Snapshot() int {
	id := s.StateDB.Snapshot()
	s.snapshots = append(s.snapshots, id)
	s.record(".save")
	return id
}

func (s *paymentWatch) RevertToSnapshot(id int) {
	s.StateDB.RevertToSnapshot(id)
	s.record(fmt.Sprintf(".restore %d", id))
}

func (s *paymentWatch) SubBalance(a common.Address, v *uint256.Int) {
	s.StateDB.SubBalance(a, v)
	s.record(fmt.Sprintf(".write (.sub %d %s)", s.id(a), v.ToBig()))
}

func (s *paymentWatch) AddBalance(a common.Address, v *uint256.Int) {
	s.StateDB.AddBalance(a, v)
	s.record(fmt.Sprintf(".write (.add %d %s)", s.id(a), v.ToBig()))
}

func (s *paymentWatch) SetNonce(a common.Address, n uint64) {
	s.StateDB.SetNonce(a, n)
	s.record(fmt.Sprintf(".write (.nonce %d %d)", s.id(a), n))
}

func (s *paymentWatch) CreateAccount(a common.Address) {
	s.StateDB.CreateAccount(a)
	s.record(fmt.Sprintf(".write (.make %d)", s.id(a)))
}

func (s *paymentWatch) AddRefund(amount uint64) {
	s.StateDB.AddRefund(amount)
	item := fmt.Sprintf(".refund %d", amount)
	s.extra = append(s.extra, item)
	s.record(".write (" + item + ")")
}

func (s *paymentWatch) GetRefund() uint64 {
	s.measured = true
	s.left = s.st.gasRemaining
	s.counter = s.StateDB.GetRefund()
	return s.counter
}

type paymentRun struct {
	name        string
	dest, miner int
	value, tip  int64
	missing     bool
	end         string
}

func recordPaymentRun(t *testing.T, x paymentRun) string {
	t.Helper()
	genesis := ghost.TestNetGenesis()
	config := genesis.Config
	if err := ghost.CheckProfile(config); err != nil {
		t.Fatal(err)
	}
	block := big.NewInt(1)
	if !config.IsEnabled(config.GetEIP1559Transition, block) || !config.IsEnabled(config.GetEIP3529Transition, block) ||
		!config.IsEnabled(config.GetEIP161abcTransition, block) {
		t.Fatal("unexpected account fee schedule")
	}
	parties := [3]common.Address{{}, common.HexToAddress("0x11112222"), common.HexToAddress("0x33334444")}
	signer := types.NewGhostAccountSigner(types.LatestSigner(config), common.Hash{0x39})
	key := ghostBlockKey(23)
	sign := func(to common.Address) *types.Transaction {
		tx, err := types.SignGhostAccountTx(signer, key, &types.GhostAccountTx{
			ChainID: config.GetChainID(), GasFeeCap: big.NewInt(20), GasTipCap: big.NewInt(x.tip),
			Gas: 200000, Nonce: 8, To: &to, Value: big.NewInt(x.value),
		})
		if err != nil {
			t.Fatal(err)
		}
		return tx
	}
	tx := sign(parties[1])
	payer, err := types.Sender(signer, tx)
	if err != nil {
		t.Fatal(err)
	}
	parties[0] = payer
	if x.dest == 0 {
		tx = sign(payer)
	}
	base := big.NewInt(7)
	msg, err := TransactionToMessage(tx, signer, base)
	if err != nil {
		t.Fatal(err)
	}
	if msg.From != payer || msg.SkipAccountChecks || msg.BlobHashes != nil {
		t.Fatal("expected a public Ghost account message")
	}

	disk := rawdb.NewMemoryDatabase()
	defer disk.Close()
	db := state.NewDatabase(disk)
	defer db.TrieDB().Close()
	fresh := func(root common.Hash) *state.StateDB {
		s, err := state.New(root, db, nil)
		if err != nil {
			t.Fatal(err)
		}
		return s
	}
	start := fresh(types.EmptyRootHash)
	start.SetBalance(payer, uint256.NewInt(8000000))
	start.SetNonce(payer, 8)
	if !x.missing {
		start.SetBalance(parties[1], uint256.NewInt(31))
		start.SetBalance(parties[2], uint256.NewInt(41))
	}
	slot := common.Hash{31: 1}
	if x.end != "" {
		start.SetState(parties[1], slot, slot)
		push := byte(vm.PUSH1)
		code := []byte{push, 0, push, 1, byte(vm.SSTORE)}
		switch x.end {
		case ".success":
			code = append(code, byte(vm.STOP))
		case ".reverted":
			code = append(code, push, 0, push, 0, byte(vm.REVERT))
		case ".exceptional":
			code = append(code, byte(vm.INVALID))
		default:
			t.Fatal("unexpected fixture")
		}
		start.SetCode(parties[1], code)
	}
	root, err := start.Commit(0, true)
	if err != nil {
		t.Fatal(err)
	}
	trace := &paymentWatch{StateDB: fresh(root), parties: parties}
	trace.SetTxContext(tx.Hash(), 0)
	header := &types.Header{Number: block, Difficulty: common.Big1, BaseFee: base, GasLimit: 500000, Time: genesis.Timestamp + 30}
	context := NewEVMBlockContext(header, nil, &parties[x.miner])
	evm := vm.NewEVM(context, NewEVMTxContext(msg), trace, config, vm.Config{})
	gas := new(GasPool).AddGas(header.GasLimit)
	trace.st = NewStateTransition(evm, msg, gas)
	seed := trace.seed()
	initial := trace.visible()
	outer := trace.Snapshot()
	result, err := trace.st.TransitionDb()
	if err != nil || result == nil || !trace.measured {
		t.Fatal("ordinary transaction", err)
	}
	if len(trace.snapshots) != 2 || outer != 0 || trace.snapshots[1] != 1 {
		t.Fatal("wrong revision sequence")
	}
	halt := ".success"
	var badOpcode *vm.ErrInvalidOpCode
	switch {
	case result.Err == nil:
	case errors.Is(result.Err, vm.ErrExecutionReverted):
		halt = ".reverted"
	case errors.As(result.Err, &badOpcode):
		halt = ".exceptional"
	default:
		t.Fatal(result.Err)
	}
	if x.end != "" {
		if len(trace.extra) != 1 || halt != x.end {
			t.Fatal("unexpected clearing path", trace.extra, halt)
		}
		if (trace.GetState(parties[1], slot) == slot) != result.Failed() || ((trace.counter == 0) != result.Failed()) {
			t.Fatal("wrong storage or refund after call")
		}
	} else if result.Failed() || len(trace.extra) != 0 {
		t.Fatal("unexpected transfer result")
	}
	if gas.Gas()+result.UsedGas != header.GasLimit || trace.GetNonce(payer) != 9 {
		t.Fatal("missing gas or nonce")
	}
	trace.RevertToSnapshot(outer)
	if trace.visible() != initial || trace.Error() != nil {
		t.Fatal("outer balance rollback failed")
	}
	if x.end != "" && trace.GetState(parties[1], slot) != slot {
		t.Fatal("outer storage rollback failed")
	}
	if final := trace.IntermediateRoot(true); final != root {
		t.Fatal("outer root changed")
	}
	return fmt.Sprintf("  -- %s\n  ⟨%s,%d,%d,⟨%d,%s,%s,%s,%s⟩,%s,[%s],⟨%d,%d⟩,%d,%d,[\n%s]⟩",
		x.name, seed, 101+x.dest, 101+x.miner, tx.Gas(), tx.GasFeeCap(), tx.GasTipCap(), base, tx.Value(), halt, strings.Join(trace.extra, ","),
		trace.left, trace.counter, result.UsedGas, result.RefundedGas, strings.Join(trace.rows, ",\n"))
}

func TestAccountJournalCalls(t *testing.T) {
	var trials []string
	for _, x := range []paymentRun{
		{"live recipient", 1, 2, 83, 4, false, ""},
		{"new recipient and beneficiary", 1, 2, 83, 4, true, ""},
		{"absent zero transfer and zero tip", 1, 2, 0, 0, true, ""},
		{"sender receives its own payment and fee", 0, 0, 83, 4, false, ""},
		{"beneficiary is recipient", 1, 1, 83, 4, false, ""},
		{"retained storage refund", 1, 2, 83, 4, false, ".success"},
		{"discarded storage refund", 1, 0, 83, 4, false, ".reverted"},
		{"exceptional halt after storage clear", 1, 1, 83, 4, false, ".exceptional"},
	} {
		t.Run(x.name, func(t *testing.T) { trials = append(trials, recordPaymentRun(t, x)) })
	}
	code := "-- Generated by signed transactions through StateTransition and EVM.Call.\nimport AccountFeeTrials\n\nnamespace Ghost.AccountJournal\n\ndef observedCalls : List CallTrial := [\n" +
		strings.Join(trials, ",\n") + "\n]\n\nend Ghost.AccountJournal\n"
	if err := os.WriteFile(os.Getenv("GHOST_ACCOUNT_CALLS"), []byte(code), 0600); err != nil {
		t.Fatal(err)
	}
}
