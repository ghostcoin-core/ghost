// Overlay in core. Observe three real SSTORE operations before STOP or
// REVERT and query both StateDB getters after applyTransaction returns.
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

type slotExecution struct {
	*testing.T
	addr              common.Address
	st                *state.StateDB
	changes, observed []string
	end               vm.OpCode
	result            error
}

func (r *slotExecution) values() string {
	a, b := common.Hash{31: 1}, common.Hash{31: 2}
	return fmt.Sprintf("(%s,%s,%s,%s)", r.st.GetState(r.addr, a).Big(), r.st.GetCommittedState(r.addr, a).Big(),
		r.st.GetState(r.addr, b).Big(), r.st.GetCommittedState(r.addr, b).Big())
}

func (*slotExecution) CaptureTxStart(uint64) {}
func (*slotExecution) CaptureTxEnd(uint64)   {}
func (*slotExecution) CaptureStart(*vm.EVM, common.Address, common.Address, bool, []byte, uint64, *big.Int) {
}
func (r *slotExecution) CaptureEnd(_ []byte, _ uint64, err error) { r.result = err }
func (r *slotExecution) CaptureEnter(vm.OpCode, common.Address, common.Address, []byte, uint64, *big.Int) {
	r.Fatal("nested execution")
}
func (*slotExecution) CaptureExit([]byte, uint64, error)                                            {}
func (*slotExecution) CaptureFault(uint64, vm.OpCode, uint64, uint64, *vm.ScopeContext, int, error) {}

func (r *slotExecution) CaptureState(_ uint64, op vm.OpCode, _, _ uint64, scope *vm.ScopeContext, _ []byte, depth int, err error) {
	if depth != 1 || err != nil || scope.Contract.Address() != r.addr {
		r.Fatal("unexpected VM trace")
	}
	switch op {
	case vm.SSTORE:
		r.changes = append(r.changes, fmt.Sprintf("(%s,%s)", scope.Stack.Back(0).ToBig(), scope.Stack.Back(1).ToBig()))
		r.observed = append(r.observed, r.values())
	case vm.STOP, vm.REVERT:
		r.end = op
		r.observed = append(r.observed, r.values())
	}
}

func TestStateFinalCalls(t *testing.T) {
	cfg := ghost.TestNetGenesis().Config
	h := &types.Header{Number: big.NewInt(2), Time: 102, Difficulty: big.NewInt(1), GasLimit: 30_000_000, BaseFee: big.NewInt(7)}
	if !cfg.IsEnabled(cfg.GetEIP658Transition, h.Number) || !cfg.IsEnabled(cfg.GetEIP161dTransition, h.Number) {
		t.Fatal("expected active receipt and finalization rules")
	}
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	trieDB := state.NewDatabase(db)
	defer trieDB.TrieDB().Close()
	st, err := state.New(types.EmptyRootHash, trieDB, nil)
	if err != nil {
		t.Fatal(err)
	}
	addr := common.Address{18: 1, 19: 43}
	push := byte(vm.PUSH1)
	var code []byte
	for i, k := range []byte{1, 2, 1} {
		code = append(code, push, byte(32*i), byte(vm.CALLDATALOAD), push, k, byte(vm.SSTORE))
	}
	// If the fourth argument is nonzero, revert *after* executing the
	// three writes. Otherwise jump over the five-byte REVERT sequence.
	code = append(code, push, 96, byte(vm.CALLDATALOAD), byte(vm.ISZERO))
	code = append(code, push, byte(len(code)+8), byte(vm.JUMPI), push, 0, push, 0, byte(vm.REVERT), byte(vm.JUMPDEST), byte(vm.STOP))
	st.SetCode(addr, code)
	st.SetState(addr, common.Hash{31: 1}, common.Hash{31: 17})
	st.SetState(addr, common.Hash{31: 2}, common.Hash{30: 1, 31: 254})
	root, err := st.Commit(1, true)
	if err != nil {
		t.Fatal(err)
	}
	st, err = state.New(root, trieDB, nil)
	if err != nil {
		t.Fatal(err)
	}
	signer := types.NewGhostAccountSigner(types.LatestSigner(cfg), common.Hash{0x39})
	var rows []string
	var used uint64
	gas := new(GasPool).AddGas(h.GasLimit)
	context := NewEVMBlockContext(h, nil, &common.Address{0x88})
	for i, args := range [][4]uint64{{33, 0, 44, 0}, {60, 71, 82, 1}, {44, 0, 44, 0}, {44, 129, 0, 0}, {77, 0, 88, 1}, {65537, 257, 66000, 0}} {
		data := make([]byte, 128)
		for j, x := range args {
			new(big.Int).SetUint64(x).FillBytes(data[32*j : 32*(j+1)])
		}
		tx, err := types.SignGhostAccountTx(signer, ghostBlockKey(23), &types.GhostAccountTx{
			ChainID: cfg.GetChainID(), Nonce: uint64(i), GasFeeCap: big.NewInt(20), GasTipCap: big.NewInt(2),
			Gas: 900000, Value: new(big.Int), To: &addr, Data: data,
		})
		if err != nil {
			t.Fatal(err)
		}
		msg, err := TransactionToMessage(tx, signer, h.BaseFee)
		if err != nil {
			t.Fatal(err)
		}
		if i == 0 {
			st.SetBalance(msg.From, uint256.NewInt(1_000_000_000))
		}
		trace := &slotExecution{T: t, addr: addr, st: st}
		evm := vm.NewEVM(context, vm.TxContext{}, st, cfg, vm.Config{Tracer: trace})
		st.SetTxContext(tx.Hash(), i)
		receipt, err := applyTransaction(msg, cfg, gas, st, h.Number, h.Hash(), tx, &used, evm)
		if err != nil {
			t.Fatal(err)
		}
		reverted := trace.end == vm.REVERT
		if len(trace.changes) != 3 || len(trace.observed) != 4 || (trace.end != vm.STOP && !reverted) ||
			reverted != (args[3] != 0) || (reverted && !errors.Is(trace.result, vm.ErrExecutionReverted)) ||
			(!reverted && trace.result != nil) || st.GetNonce(msg.From) != uint64(i)+1 {
			t.Fatalf("incomplete transaction %d", i)
		}
		rows = append(rows, fmt.Sprintf("  ⟨(%d,%d,%d,%d),[%s],[%s],%t,%d,%s⟩", args[0], args[1], args[2], args[3],
			strings.Join(trace.changes, ","), strings.Join(trace.observed, ","), reverted, receipt.Status, trace.values()))
	}
	if used+gas.Gas() != h.GasLimit {
		t.Fatal("block gas mismatch")
	}
	root, err = st.Commit(2, true)
	if err != nil {
		t.Fatal(err)
	}
	st, err = state.New(root, trieDB, nil)
	if err != nil {
		t.Fatal(err)
	}
	last := (&slotExecution{T: t, addr: addr, st: st}).values()
	if err := st.Error(); err != nil {
		t.Fatal(err)
	}
	out := "-- Generated by record_call_test.go with signed account transactions.\nimport StateCalls\n\nnamespace Ghost.StateFinal\n\n" +
		"def observedCalls : List Call := [\n" + strings.Join(rows, ",\n") + "]\n\ndef reopened : Sample := " + last + "\n\nend Ghost.StateFinal\n"
	if err := os.WriteFile(os.Getenv("SLOT_CALLS"), []byte(out), 0600); err != nil {
		t.Fatal(err)
	}
}
