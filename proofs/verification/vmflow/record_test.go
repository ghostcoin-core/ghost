// Compiled as an overlay in the pinned node's core package.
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

type flowProgram struct {
	name              string
	code              []byte
	gas               uint64
	data, slots, warm []byte
}

// Stable synthetic header values let the production GetHashFn exercise
// its cache and the full 256-block opcode window without a live chain.
type flowChain struct{ ChainContext }

func flowHeaderValue(n uint64) common.Hash {
	return common.BigToHash(new(big.Int).SetUint64(n + 32))
}

func (flowChain) GetHeader(label common.Hash, n uint64) *types.Header {
	if n == 0 || n > 256 || flowHeaderValue(n) != label {
		return nil
	}
	return &types.Header{Number: new(big.Int).SetUint64(n), ParentHash: flowHeaderValue(n - 1)}
}

func flowPrograms() []flowProgram {
	var cases []flowProgram
	add := func(label string, gas uint64, code ...byte) {
		cases = append(cases, flowProgram{name: label, code: code, gas: gas})
	}
	add("zeroBudget", 0, 0x00)
	add("implicitStop", 2, 0x5f)
	add("shortPush1", 3, 0x60)
	add("shortPush32", 3, 0x7f, 0x12, 0x34)
	add("skipData", 32, 0x63, 0x5b, 0x20, 0x56, 0xff, 0x58, 0x5a, 0x00)
	add("jump", 12, 0x60, 4, 0x56, 0x00, 0x5b, 0)
	add("jumpData", 32, 0x60, 4, 0x56, 0x60, 0x5b, 0)
	add("jumpEnd", 32, 0x60, 3, 0x56)
	add("jumpWrongByte", 32, 0x60, 3, 0x56, 0)
	add("wideJump", 32, 0x68, 1, 0, 0, 0, 0, 0, 0, 0, 11, 0x56, 0x5b)
	add("zeroCondition", 15, 0x5f, 0x60, 99, 0x57, 0)
	add("nonzeroCondition", 16, 0x60, 1, 0x60, 99, 0x57, 0)
	add("skippedInvalid", 32, 0x60, 1, 0x60, 6, 0x57, 0xfe, 0x5b, 0)
	add("countedLoop", 144, 0x60, 3, 0x5b, 0x60, 1, 0x90, 0x03, 0x80, 0x60, 2, 0x57, 0)
	add("outOfGasLoop", 30, 0x5b, 0x5f, 0x56)
	add("unpaidPush", 2, 0x60, 1)
	add("underflow", 0, 0x57)
	add("invalid", 100, 0xfe)
	add("invalidGap", 100, 0x0e)
	add("arithmetic", 100, 0x60, 2, 0x60, 3, 0x01, 0x60, 4, 0x02, 0x60, 5, 0x90, 0x04, 0x60, 3, 0x90, 0x06, 0)
	add("zeroDivisor", 100, 0x5f, 0x60, 9, 0x04, 0x60, 12, 0x06, 0)
	add("wrap", 100, 0x60, 1, 0x5f, 0x03, 0x60, 1, 0x01, 0)
	add("compare", 100, 0x60, 9, 0x60, 8, 0x10, 0x60, 8, 0x11, 0x5f, 0x14, 0x15, 0)
	add("bits", 100, 0x60, 5, 0x60, 3, 0x16, 0x60, 0x80, 0x17, 0x60, 1, 0x18, 0x19, 0x60, 31, 0x1a, 0)
	add("shift", 100, 0x60, 5, 0x60, 8, 0x1b, 0x60, 4, 0x1c, 0x61, 1, 0, 0x1b, 0)
	add("signedDiv", 100, 0x60, 3, 0x60, 7, 0x5f, 0x03, 0x05, 0)
	add("signedRem", 100, 0x60, 3, 0x60, 7, 0x5f, 0x03, 0x07, 0)
	add("negativeDivisor", 100, 0x60, 3, 0x5f, 0x03, 0x60, 7, 0x05, 0)
	add("signedZero", 100, 0x5f, 0x60, 7, 0x05, 0x60, 7, 0x07, 0)
	add("signedLimit", 100, 0x5f, 0x19, 0x60, 1, 0x60, 255, 0x1b, 0x05, 0)
	add("fullAdd", 100, 0x60, 3, 0x60, 1, 0x5f, 0x19, 0x08, 0)
	add("fullMul", 100, 0x60, 3, 0x60, 2, 0x60, 1, 0x60, 255, 0x1b, 0x09, 0)
	add("zeroModulus", 100, 0x5f, 0x60, 9, 0x60, 2, 0x08, 0x60, 9, 0x60, 2, 0x09, 0)
	add("signExtend", 100, 0x60, 128, 0x5f, 0x0b, 0x61, 255, 127, 0x5f, 0x0b, 0x60, 32, 0x0b, 0)
	add("signedCompare", 100, 0x5f, 0x5f, 0x19, 0x12, 0x5f, 0x19, 0x60, 1, 0x13, 0)
	add("shiftSigned", 100, 0x60, 7, 0x5f, 0x03, 0x60, 1, 0x1d, 0)
	add("shiftBoundary", 100, 0x60, 128, 0x5f, 0x0b, 0x61, 1, 0, 0x1d, 0x61, 1, 1, 0x1d, 0)
	add("shiftPositive", 100, 0x60, 128, 0x61, 1, 1, 0x1d, 0)
	add("underAddmod", 100, 0x60, 1, 0x60, 2, 0x08, 0)
	add("shortMulmod", 13, 0x5f, 0x5f, 0x5f, 0x09, 0)
	add("senderContext", 100, 0x30, 0x32, 0x33, 0x3a, 0x3d, 0x47, 0)
	add("blockContext", 100, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x48, 0)
	add("ancestorWindow", 200, 0x5f, 0x40, 0x60, 1, 0x40, 0x61, 1, 0, 0x40, 0x61, 1, 1, 0x40, 0x60, 2, 0x40, 0)
	add("ancestorOverflow", 100, 0x68, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0x40, 0)
	add("retainBalance", 30000, 0x47, 0x60, 2, 0x55, 0x47, 0)
	add("rollbackBalance", 30000, 0x47, 0x60, 2, 0x55, 0x47, 0x5f, 0x5f, 0xfd)
	add("value", 100, 0x34, 0x50, 0x38, 0x58, 0x5a, 0)
	add("writeReturn", 100, 0x60, 42, 0x5f, 0x53, 0x60, 1, 0x5f, 0x60, 1, 0x5e, 0x59, 0x60, 2, 0x5f, 0xf3)
	add("wordReturn", 100, 0x61, 1, 2, 0x5f, 0x52, 0x5f, 0x51, 0x60, 2, 0x60, 30, 0xf3)
	add("copyCode", 100, 0x60, 4, 0x60, 9, 0x5f, 0x39, 0x60, 4, 0x5f, 0xf3, 0x58, 0x59)
	add("zeroLength", 5, 0x5f, 0x5f, 0xf3)
	add("memoryOverflow", 100, 0x68, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0x51)
	add("unpaidExpansion", 5, 0x5f, 0x51)
	add("revertOutput", 100, 0x60, 99, 0x5f, 0x53, 0x60, 1, 0x5f, 0xfd)
	add("transient", 300, 0x60, 33, 0x5f, 0x5d, 0x5f, 0x5c, 0)
	add("coldWrite", 30000, 0x60, 42, 0x60, 1, 0x55, 0x60, 1, 0x54, 0)
	add("restoreZero", 30000, 0x60, 42, 0x5f, 0x55, 0x5f, 0x5f, 0x55, 0x5f, 0x54, 0)
	add("unfundedStore", 10000, 0x60, 42, 0x5f, 0x55, 0)
	add("sentry", 2304, 0x5f, 0x5f, 0x55, 0)
	add("unpaidLoad", 2101, 0x5f, 0x54, 0)
	cases = append(cases,
		flowProgram{"input", []byte{0x36, 0x5f, 0x35, 0x60, 5, 0x5f, 0x5f, 0x37, 0x60, 5, 0x5f, 0xf3}, 100, []byte{2, 0, 7}, nil, nil},
		flowProgram{"prewarmed", []byte{0x60, 1, 0x54, 0x60, 1, 0x55, 0x60, 1, 0x54, 0}, 1000, nil, []byte{1}, []byte{1, 1}},
		flowProgram{"restoreOriginal", []byte{0x5f, 0x60, 1, 0x55, 0x60, 9, 0x60, 1, 0x55, 0}, 30000, nil, []byte{1}, nil},
	)
	for _, x := range []struct {
		name   string
		suffix []byte
	}{
		{"clear", []byte{0}}, {"rollback", []byte{0x5f, 0x5f, 0xfd}}, {"burn", []byte{0xfe}},
		{"failedJump", []byte{0x60, 42, 0x56}}, {"failedAfterClear", []byte{0x60, 42, 0x5f, 0x55}},
	} {
		code := append([]byte{0x5f, 0x60, 1, 0x55}, x.suffix...)
		cases = append(cases, flowProgram{x.name, code, 12000, nil, []byte{1}, nil})
	}
	var many []byte
	slots := []byte{1, 2, 3, 4, 5, 6}
	for _, key := range slots {
		many = append(many, 0x5f, 0x60, key, 0x55)
	}
	cases = append(cases, flowProgram{"cap", append(many, 0), 40000, nil, slots, nil})
	return cases
}

func flowList(items []string) string { return "[" + strings.Join(items, ",") + "]" }
func flowBytes(bs []byte) string {
	var items []string
	for _, b := range bs {
		items = append(items, fmt.Sprint(b))
	}
	return flowList(items)
}

// Read-only interpreter and transaction callbacks. A deferred fault
// after CaptureState is not a second dispatch.
type flowTrace struct {
	t                               *testing.T
	env                             *vm.EVM
	gas, limit, left, rest, counter uint64
	events                          []string
	last                            vm.OpCode
	why                             string
	out                             []byte
}

func (x *flowTrace) CaptureTxStart(limit uint64) { x.limit = limit }
func (x *flowTrace) CaptureTxEnd(rest uint64)    { x.rest = rest }
func (x *flowTrace) CaptureStart(env *vm.EVM, from, to common.Address, create bool, input []byte, gas uint64, value *big.Int) {
	if create || x.env != nil {
		x.t.Fatal("unexpected top frame")
	}
	x.env = env
	x.gas = gas
}
func (x *flowTrace) CaptureEnter(vm.OpCode, common.Address, common.Address, []byte, uint64, *big.Int) {
	x.t.Fatal("nested call outside profile")
}
func (x *flowTrace) CaptureExit([]byte, uint64, error)                                            { x.t.Fatal("nested exit outside profile") }
func (x *flowTrace) CaptureFault(uint64, vm.OpCode, uint64, uint64, *vm.ScopeContext, int, error) {}
func (x *flowTrace) CaptureState(pc uint64, op vm.OpCode, gas, cost uint64, scope *vm.ScopeContext, rData []byte, depth int, err error) {
	if depth != 1 {
		x.t.Fatal("wrong depth")
	}
	stack := scope.Stack.Data()
	top := new(big.Int)
	if len(stack) > 0 {
		top = stack[len(stack)-1].ToBig()
	}
	x.events = append(x.events, fmt.Sprintf("⟨%d,%d,%d,%d,%s⟩", pc, byte(op), gas, len(stack), top))
	x.last = op
}
func (x *flowTrace) CaptureEnd(output []byte, gasUsed uint64, err error) {
	if x.gas < gasUsed || x.env == nil || x.why != "" {
		x.t.Fatal("bad frame accounting")
	}
	x.left = x.gas - gasUsed
	x.out = append([]byte{}, output...)
	x.counter = x.env.StateDB.GetRefund()
	var under *vm.ErrStackUnderflow
	var over *vm.ErrStackOverflow
	var unknown *vm.ErrInvalidOpCode
	switch {
	case err == nil && x.last == vm.RETURN:
		x.why = "returned"
	case err == nil && x.last == vm.STOP:
		x.why = "stop"
	case errors.Is(err, vm.ErrExecutionReverted):
		x.why = "reverted"
	case errors.Is(err, vm.ErrInvalidJump):
		x.why = "badJump"
	case errors.Is(err, vm.ErrOutOfGas):
		x.why = "noGas"
	case errors.Is(err, vm.ErrGasUintOverflow):
		x.why = "gasOverflow"
	case errors.As(err, &under):
		x.why = "underflow"
	case errors.As(err, &over):
		x.why = "overflow"
	case errors.As(err, &unknown):
		x.why = "invalid"
	default:
		x.t.Fatalf("unexpected exit at %s: %v", x.last, err)
	}
}
func flowRecord(t *testing.T, p flowProgram) (string, int) {
	t.Helper()
	// Synthetic already-admitted public message. The envelope supplies
	// transaction metadata to applyTransaction only. No signing or key use.
	g := ghost.TestNetGenesis()
	sender, target, miner := common.Address{0x15}, common.Address{0x16}, common.Address{0x17}
	var access types.AccessList
	if len(p.warm) > 0 {
		a := types.AccessTuple{Address: target}
		for _, k := range p.warm {
			a.StorageKeys = append(a.StorageKeys, common.Hash{31: k})
		}
		access = append(access, a)
	}
	msg := &Message{
		From: sender, To: &target, Value: big.NewInt(101), GasPrice: big.NewInt(11), GasFeeCap: big.NewInt(20),
		GasTipCap: big.NewInt(4), Data: p.data, AccessList: access, ExtraIntrinsicGas: 62744,
	}
	intrinsic, err := msg.intrinsicGas(false, true, true, true)
	if err != nil {
		t.Fatal(err)
	}
	msg.GasLimit = intrinsic + p.gas
	tx := types.NewTx(&types.GhostAccountTx{
		ChainID: g.Config.GetChainID(), To: &target, Value: msg.Value, Gas: msg.GasLimit, GasTipCap: msg.GasTipCap,
		GasFeeCap: msg.GasFeeCap, Data: p.data, AccessList: access,
	})
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	backend := state.NewDatabase(db)
	open := func(root common.Hash) *state.StateDB {
		s, err := state.New(root, backend, nil)
		if err != nil {
			t.Fatal(err)
		}
		return s
	}
	st := open(types.EmptyRootHash)
	st.SetBalance(sender, uint256.NewInt(4_000_101))
	st.SetBalance(target, uint256.NewInt(19))
	st.SetBalance(miner, uint256.NewInt(29))
	st.SetCode(target, p.code)
	var initial []string
	for _, k := range p.slots {
		st.SetState(target, common.Hash{31: k}, common.Hash{31: 9})
		initial = append(initial, fmt.Sprintf("(%d,9)", k))
	}
	root, err := st.Commit(0, true)
	if err != nil {
		t.Fatal(err)
	}
	st = open(root)
	st.SetTxContext(tx.Hash(), 0)
	before := uint64(17000)
	pool := new(GasPool).AddGas(800000)
	header := &types.Header{Number: big.NewInt(257), ParentHash: flowHeaderValue(256), Difficulty: big.NewInt(37), BaseFee: big.NewInt(7), GasLimit: 817000, Time: g.Timestamp + 30}
	ctx := NewEVMBlockContext(header, flowChain{}, &miner)
	tr := &flowTrace{t: t}
	evm := vm.NewEVM(ctx, NewEVMTxContext(msg), st, g.Config, vm.Config{Tracer: tr})
	receipt, err := applyTransaction(msg, g.Config, pool, st, header.Number, common.Hash{}, tx, &before, evm)
	if err != nil {
		t.Fatalf("%s: %v", p.name, err)
	}
	if tr.gas != p.gas || tr.limit != msg.GasLimit || len(tr.events) == 0 || tr.why == "" ||
		receipt.Type != tx.Type() || receipt.CumulativeGasUsed != before || len(receipt.Logs) != 0 {
		t.Fatalf("unexpected frame or receipt for %s", p.name)
	}
	after, err := st.Commit(header.Number.Uint64(), true)
	if err != nil {
		t.Fatal(err)
	}
	read := open(after)
	if read.GetNonce(sender) != 1 {
		t.Fatal("sender nonce")
	}
	var slots []string
	for k := byte(0); k < 7; k++ {
		slots = append(slots, read.GetState(target, common.Hash{31: k}).Big().String())
	}
	balances := []string{read.GetBalance(sender).ToBig().String(), read.GetBalance(target).ToBig().String(), read.GetBalance(miner).ToBig().String()}
	if err := read.Error(); err != nil {
		t.Fatal(err)
	}
	result := fmt.Sprintf("⟨.%s,%d,%d,%s,%t,%d,%d,%d,%d,%s,%s⟩", tr.why, tr.left, tr.counter,
		flowBytes(tr.out), receipt.Status == types.ReceiptStatusSuccessful, receipt.GasUsed,
		receipt.CumulativeGasUsed, tr.rest, pool.Gas(), flowList(balances), flowList(slots))
	return fmt.Sprintf("  ⟨%q,%s,%s,%s,%s,%d,%d,\n    %s,\n    %s⟩", p.name, flowBytes(p.code),
		flowBytes(p.data), flowList(initial), flowBytes(p.warm), p.gas, intrinsic, flowList(tr.events), result), len(tr.events)
}

func TestVMFlowProjection(t *testing.T) {
	var rows []string
	n := 0
	for _, p := range flowPrograms() {
		row, events := flowRecord(t, p)
		rows = append(rows, row)
		n += events
	}
	src := "-- Generated by the pinned core processor and VM.\nimport FlowTrials\n\nnamespace Ghost.VMFlow\n\ndef observed : List Trial := [\n" + strings.Join(rows, ",\n") + "\n]\n\nend Ghost.VMFlow\n"
	if err := os.WriteFile(os.Getenv("GHOST_VM_FLOW"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	t.Logf("%d real frames, %d VM dispatches, %d committed slot reads", len(rows), n, len(rows)*7)
}
