// Compiled in the pinned core package together with the vmflow overlay.
package core

import (
	"bytes"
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

type statefulCase struct {
	name        string
	code, guest []byte
	gas         uint64
	warm        bool
}

var statefulParent = common.Address{0x16}
var statefulChild = common.Address{18: 0x10, 19: 0x31}

func statefulCases() []statefulCase {
	var rows []statefulCase
	join := func(items ...[]byte) []byte {
		var ret []byte
		for _, item := range items {
			ret = append(ret, item...)
		}
		return ret
	}
	clear := []byte{0x5f, 0x5f, 0x55}
	clearOne := []byte{0x5f, 0x60, 1, 0x55}
	// A parent value, log and transient word all precede the call. The
	// child can reuse the same slot, input and output addresses.
	note := []byte{0x60, 0x42, 0x5f, 0x53, 0x60, 11, 0x60, 1, 0x5f, 0xa1}
	temp := []byte{0x60, 32, 0x5f, 0x5d}
	early := join(clear, temp, note)
	normal := []byte{0x50, 0x5f, 0x54, 0x5f, 0x5c, 0x3d, 0x60, 4, 0x5f, 0xa0, 0x60, 4, 0x5f, 0xf3}
	restore := join([]byte{0x60, 9, 0x5f, 0x55}, normal)
	revert := []byte{0x60, 4, 0x5f, 0xfd}
	abort := []byte{0xfe}
	stop := []byte{0}
	response := []byte{0x60, 0x67, 0x5f, 0x53, 0x60, 1, 0x5f, 0xf3}
	reject := join(note, revert)
	trace := []byte{0x30, 0x33, 0x34, 0x36, 0x5f, 0x35, 0x5f, 0x5c, 0x5f, 0x54, 0x60, 1, 0x54}
	save := []byte{0x60, 99, 0x5f, 0x5d, 0x5f, 0x5c, 0x60, 2, 0x55}
	logged := join(clear, clearOne, save, note, response)
	push := func(name string, gas uint64, request uint16, static bool, value byte, before, child, tail []byte, warm bool) {
		args := []byte{0x60, 4, 0x5f, 0x60, 2, 0x5f}
		op := byte(vm.STATICCALL)
		if !static {
			args = append(args, 0x60, value)
			op = byte(vm.CALL)
		}
		args = append(args, 0x61, 0x10, 0x31, 0x61, byte(request>>8), byte(request), op)
		rows = append(rows, statefulCase{name, join(before, args, tail), child, gas, warm})
	}
	// Select the exact value argument independently from the top-level
	// public transaction, which has zero value.
	call := func(name string, value byte, child, tail []byte, warm bool) {
		push(name, 95000, 55000, false, value, early, child, tail, warm)
	}
	for _, warm := range []bool{false, true} {
		label := map[bool]string{false: "cold", true: "warm"}[warm]
		call(label+"Zero", 0, stop, normal, warm)
		call(label+"Transfer", 77, join(trace, response), normal, warm)
		call(label+"Echo", 1, []byte{0x36, 0x5f, 0x5f, 0x37, 0x60, 3, 0x5f, 0xf3}, normal, warm)
		call(label+"Overwrite", 0, []byte{0x60, 4, 0x5f, 0x55, 0x5f, 0x54, 0}, restore, warm)
	}
	for _, warm := range []bool{false, true} {
		label := map[bool]string{false: "cold", true: "warm"}[warm]
		call(label+"Pair", 3, logged, normal, warm)
		call(label+"Restore", 2, join(clear, []byte{0x60, 11, 0x5f, 0x55}, response), restore, warm)
		call(label+"Recreate", 9, join(save, []byte{0x5f, 0x60, 2, 0x55}, response), normal, warm)
		call(label+"Repeat", 1, join(clearOne, clearOne, clear, clear, response), restore, warm)
	}
	call("childRevert", 77, join(clear, save, reject), normal, false)
	call("childInvalid", 2, join(clear, save, note, abort), restore, false)
	call("childWarmRevert", 3, join(clear, clearOne, reject), restore, true)
	call("childShort", 1, join(clear, []byte{0x01}), normal, true)
	call("childBounds", 3, join(clear, []byte{0x60, 1, 0x5f, 0x5f, 0x3e}), normal, false)
	push("childSentry", 45000, 2304, false, 0, early, clear, normal, false)
	push("childUnpaid", 45000, 5003, false, 0, early, clear, normal, false)
	push("childPaid", 45000, 5004, false, 0, early, clear, normal, false)
	call("parentRevert", 31, logged, revert, false)
	call("parentInvalid", 2, logged, abort, true)
	call("bothRevert", 5, join(clear, save, reject), revert, true)
	call("bothInvalid", 1, join(save, note, abort), abort, false)
	call("parentBounds", 3, logged, []byte{0x60, 2, 0x5f, 0x5f, 0x3e}, false)
	call("parentReturnCopy", 4, join(save, reject), []byte{0x60, 2, 0x5f, 0x60, 2, 0x3e, 0x60, 4, 0x5f, 0xf3}, true)
	push("parentShort", 32000, 65535, false, 0, early, abort, restore, false)
	push("parentCapped", 32000, 65535, false, 1, early, join(clear, response), normal, false)
	static := func(name string, budget uint16, child, tail []byte, warm bool) {
		push(name, 95000, budget, true, 0, early, child, tail, warm)
	}
	static("read", 45000, join(trace, response), normal, false)
	static("warmRead", 45000, join(trace, response), restore, true)
	static("readRevert", 45000, join(trace, revert), normal, false)
	static("readOuterFail", 45000, join(trace, response), revert, false)
	static("readChildShort", 2101, []byte{0x5f, 0x54, 0}, normal, false)
	static("readChildExact", 2102, []byte{0x5f, 0x54, 0}, normal, false)
	static("staticUnpaid", 5003, clear, normal, false)
	static("staticPaid", 5004, clear, normal, false)
	static("protectStorage", 50000, join(trace, clearOne), normal, true)
	static("protectTransient", 50000, join(trace, temp), restore, false)
	for n := byte(0); n <= 4; n++ {
		var code []byte
		for j := n; j != 0; j-- {
			code = append(code, 0x60, j)
		}
		code = append(code, 0x5f, 0x5f, 0xa0+n)
		static(fmt.Sprintf("protectLog%d", n), 3000, code, normal, false)
	}
	static("protectStackFirst", 100, []byte{0x55}, normal, false)
	// Exercise control flow in both frames. Each destination is a byte
	// offset in its own frame. The two payload cases use a JUMPDEST byte
	// inside PUSH data so that the frame ends at the rejected jump.
	jump := []byte{0x60, 5, 0x56, 0x60, 0x5b, 0x5b}
	loop := []byte{0x60, 3, 0x5b, 0x60, 1, 0x90, 0x03, 0x80, 0x60, 2, 0x57, 0x50}
	call("childJump", 2, join(jump, clear, response), normal, false)
	call("childJumpData", 3, join(clear, []byte{0x60, 7, 0x56, 0x60, 0x5b, 0}), normal, true)
	call("childLoop", 11, join(loop, clear, note, response), restore, false)
	static("staticLoop", 29, []byte{0x5b, 0x5f, 0x56}, normal, false)
	push("parentLoop", 95000, 35000, false, 2, join(loop, early), join(clear, response), normal, true)
	push("parentJumpData", 95000, 35000, false, 3, join([]byte{0x60, 0x5b, 0x50}, early), join(clear, response), []byte{0x60, 1, 0x56}, false)
	// The external instruction consumes the operand bytes and leaves
	// one success flag on the parent stack. JUMPI uses that flag.
	for _, exit := range []struct {
		name string
		tail []byte
	}{
		{"take", response}, {"skip", revert},
	} {
		body := join([]byte{0x58, 0x3a, 0x43, 0x48, 0x5a, 0x60, 2, 0x60, 6, 0x05, 0x60, 2, 0x55}, exit.tail)
		// 15 call setup bytes and 6 bytes until the success label.
		tail := []byte{0x60, byte(len(early) + 15 + 6), 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0}
		call("parentFlag"+exit.name, 4, body, tail, false)
	}
	return rows
}

type statefulTrace struct {
	*flowTrace
	state                                           *state.StateDB
	cut, children                                   int
	lastChild                                       vm.OpCode
	entered, exited, final, inner, memory, returned string
}

func statefulWords(st *state.StateDB, a common.Address) string {
	var words []string
	for i := byte(0); i < 3; i++ {
		k := common.Hash{31: i}
		words = append(words, st.GetState(a, k).Big().String())
	}
	return flowList(words)
}

func statefulAccount(st *state.StateDB, a common.Address) string {
	var warm, temp []string
	for i := byte(0); i < 3; i++ {
		k := common.Hash{31: i}
		_, seen := st.SlotInAccessList(a, k)
		warm = append(warm, fmt.Sprint(seen))
		temp = append(temp, st.GetTransientState(a, k).Big().String())
	}
	return fmt.Sprintf("⟨%s,%s,%s,%s⟩", st.GetBalance(a).ToBig(), statefulWords(st, a), flowList(warm), flowList(temp))
}

func (x *statefulTrace) snapshot() string {
	return fmt.Sprintf("⟨%s,%s,%t,%d,%d⟩", statefulAccount(x.state, statefulParent), statefulAccount(x.state, statefulChild),
		x.state.AddressInAccessList(statefulChild), x.state.GetRefund(), len(x.state.Logs())-1)
}

func (x *statefulTrace) CaptureState(pc uint64, op vm.OpCode, gas, cost uint64, scope *vm.ScopeContext, rData []byte, depth int, err error) {
	if depth == 2 {
		x.lastChild = op
	}
	if depth == 1 && x.exited != "" && x.memory == "" {
		x.memory = flowBytes(scope.Memory.Data())
		x.returned = flowBytes(rData)
	}
	x.flowTrace.CaptureState(pc, op, gas, cost, scope, rData, depth, err)
}

func (x *statefulTrace) CaptureEnter(op vm.OpCode, from, to common.Address, input []byte, gas uint64, value *big.Int) {
	if x.entered != "" || from != statefulParent || to != statefulChild || (op != vm.CALL && op != vm.STATICCALL) {
		x.t.Fatal("unexpected nested execution")
	}
	x.flowTrace.CaptureEnter(op, from, to, input, gas, value)
	x.entered = x.snapshot()
	x.cut = len(x.events) - 1
}

func (x *statefulTrace) CaptureExit(out []byte, used uint64, err error) {
	if x.active == nil || len(x.active.events) == 0 || x.exited != "" || used > x.active.gas {
		x.t.Fatal("unexpected child exit")
	}
	x.children = len(x.active.events)
	// CaptureEnd already classifies ordinary interpreter errors. The
	// stateful child projection also distinguishes a static write.
	protection := errors.Is(err, vm.ErrWriteProtection)
	why := "invalid"
	if !protection {
		reason := &flowTrace{t: x.t, env: x.env, gas: x.active.gas, last: x.lastChild}
		reason.CaptureEnd(out, used, err)
		why = reason.why
	}
	x.inner = fmt.Sprintf(".%s,%t", why, protection)
	x.flowTrace.CaptureExit(out, used, err)
	x.exited = x.snapshot()
}

func (x *statefulTrace) CaptureEnd(out []byte, used uint64, err error) {
	x.flowTrace.CaptureEnd(out, used, err)
	x.final = x.snapshot()
}

func observeStateful(t *testing.T, p statefulCase) (string, int, int) {
	t.Helper()
	g := ghost.TestNetGenesis()
	sender, creator, miner := common.Address{0x15}, statefulParent, common.Address{0x17}
	var access types.AccessList
	if p.warm {
		access = types.AccessList{
			{Address: creator, StorageKeys: []common.Hash{{}}},
			{Address: statefulChild, StorageKeys: []common.Hash{{31: 1}}},
		}
	}
	msg := &Message{From: sender, To: &creator, Value: new(big.Int), GasPrice: big.NewInt(11),
		GasFeeCap: big.NewInt(20), GasTipCap: big.NewInt(4), AccessList: access, ExtraIntrinsicGas: 62744}
	intrinsic, err := msg.intrinsicGas(false, true, true, true)
	if err != nil {
		t.Fatal(err)
	}
	msg.GasLimit = intrinsic + p.gas
	tx := types.NewTx(&types.GhostAccountTx{ChainID: g.Config.GetChainID(), To: &creator,
		Value: msg.Value, Gas: msg.GasLimit, GasTipCap: msg.GasTipCap, GasFeeCap: msg.GasFeeCap, AccessList: access})
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	backend := state.NewDatabase(db)
	open := func(root common.Hash) *state.StateDB {
		st, err := state.New(root, backend, nil)
		if err != nil {
			t.Fatal(err)
		}
		return st
	}
	st := open(types.EmptyRootHash)
	st.SetBalance(sender, uint256.NewInt(4_000_101))
	st.SetBalance(creator, uint256.NewInt(77))

	st.SetCode(creator, p.code)
	st.SetBalance(statefulChild, uint256.NewInt(41))
	st.SetCode(statefulChild, p.guest)
	st.SetBalance(miner, uint256.NewInt(29))
	st.SetState(creator, common.Hash{}, common.Hash{31: 9})
	st.SetState(creator, common.Hash{31: 1}, common.Hash{31: 7})
	st.SetState(statefulChild, common.Hash{}, common.Hash{31: 11})
	st.SetState(statefulChild, common.Hash{31: 1}, common.Hash{31: 13})
	root, err := st.Commit(0, true)
	if err != nil {
		t.Fatal(err)
	}
	st = open(root)
	// Start with a previous transaction's log and a nonzero global index.
	old, next, block := common.Hash{31: 201}, common.Hash{31: 202}, common.Hash{31: 73}
	if tx.Hash() == old || tx.Hash() == next {
		t.Fatal("expected three distinct transaction labels")
	}
	st.SetTxContext(old, 0)
	st.AddLog(&types.Log{Address: miner, Data: []byte{19}})
	st.Finalise(false)
	st.SetTxContext(tx.Hash(), 1)
	before := uint64(17000)
	pool := new(GasPool).AddGas(800000)
	header := &types.Header{Number: big.NewInt(257), ParentHash: flowHeaderValue(256), Difficulty: big.NewInt(37), BaseFee: big.NewInt(7), GasLimit: 817000, Time: g.Timestamp + 30}
	ctx := NewEVMBlockContext(header, flowChain{}, &miner)

	tr := &statefulTrace{flowTrace: &flowTrace{t: t}, state: st}
	evm := vm.NewEVM(ctx, NewEVMTxContext(msg), st, g.Config, vm.Config{Tracer: tr})
	receipt, err := applyTransaction(msg, g.Config, pool, st, header.Number, block, tx, &before, evm)
	if err != nil {
		t.Fatalf("%s: %v", p.name, err)
	}

	if evm.Cancelled() || tr.gas != p.gas || tr.limit != msg.GasLimit || tr.cut < 1 ||
		tr.why == "" || len(tr.contacts) != 1 || tr.memory == "" || tr.final == "" ||
		receipt.Type != tx.Type() || receipt.CumulativeGasUsed != before || receipt.TransactionIndex != 1 {
		t.Fatalf("incomplete nested execution %s", p.name)
	}
	var logs []string
	for _, l := range receipt.Logs {
		// Use opaque transaction label 1 only after checking the actual hash.
		if l.TxHash != tx.Hash() || l.Removed {
			t.Fatalf("wrong transaction or removed log for %s", p.name)
		}
		var topics []string
		for _, topic := range l.Topics {
			topics = append(topics, topic.Big().String())
		}
		logs = append(logs, fmt.Sprintf("⟨%s,⟨%s,%s⟩,%d,1,%d,%s,%d⟩", l.Address.Big(),
			flowList(topics), flowBytes(l.Data), l.BlockNumber, l.TxIndex, l.BlockHash.Big(), l.Index))
	}
	earlier := st.GetLogs(old, 257, block)
	if len(earlier) != 1 || earlier[0].Index != 0 || earlier[0].TxHash != old || earlier[0].TxIndex != 0 ||
		earlier[0].Address != miner || len(earlier[0].Data) != 1 || earlier[0].Data[0] != 19 {
		t.Fatalf("earlier log changed for %s", p.name)
	}
	st.SetTxContext(next, 2)
	probe := &types.Log{Address: sender}
	st.AddLog(probe)
	if probe.Index != uint(1+len(receipt.Logs)) {
		t.Fatalf("unexpected next log index for %s", p.name)
	}

	after, err := st.Commit(header.Number.Uint64(), true)
	if err != nil {
		t.Fatal(err)
	}
	read := open(after)
	if read.GetNonce(sender) != 1 || !bytes.Equal(read.GetCode(creator), p.code) || !bytes.Equal(read.GetCode(statefulChild), p.guest) {
		t.Fatal("unexpected nonce or code")
	}
	durable := fmt.Sprintf("⟨%s,%s,%s,%s⟩", read.GetBalance(creator).ToBig(), statefulWords(read, creator),
		read.GetBalance(statefulChild).ToBig(), statefulWords(read, statefulChild))
	if read.Error() != nil {
		t.Fatal(read.Error())
	}
	result := fmt.Sprintf("⟨.%s,%d,%d,%s,%t,%d,%d,%d,%d,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s⟩",
		tr.why, tr.left, tr.counter, flowBytes(tr.out), receipt.Status == types.ReceiptStatusSuccessful,
		receipt.GasUsed, receipt.CumulativeGasUsed, tr.rest, pool.Gas(), read.GetBalance(sender).ToBig(), read.GetBalance(miner).ToBig(),
		flowList(logs), tr.contacts[0], tr.inner, tr.memory, tr.returned, tr.entered, tr.exited, tr.final, durable)
	row := fmt.Sprintf("  ⟨%q,%s,%s,%t,%d,%d,⟨%d,%d,%d⟩,%s,%s⟩", p.name, flowBytes(p.code), flowBytes(p.guest),
		p.warm, p.gas, intrinsic, tr.cut, tr.children-1, len(tr.events)-tr.cut-2, flowList(tr.events), result)
	return row, len(tr.events), tr.children
}

func TestVMStatefulProjection(t *testing.T) {
	var rows []string
	var parent, inner int
	for _, p := range statefulCases() {
		row, events, children := observeStateful(t, p)
		rows = append(rows, row)
		parent += events
		inner += children
	}
	src := "-- Generated by the pinned core processor and VM.\nimport StatefulTrials\n\nnamespace Ghost.VMStateful\n\n"
	names := []string{"ordinaryCalls", "dirtySlots", "childFailures", "parentFailures", "staticReads", "staticWrites", "controlFlow"}
	if len(rows) != 8*len(names) {
		t.Fatal("review fixture groups")
	}
	for i, name := range names {
		src += "def " + name + " : List Trial := [\n" + strings.Join(rows[8*i:8*(i+1)], ",\n") + "\n]\n\n"
	}
	src += "def observed := " + strings.Join(names, " ++ ") + "\n\nend Ghost.VMStateful\n"
	if err := os.WriteFile(os.Getenv("GHOST_VM_STATEFUL"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	t.Logf("%d nested transactions, %d parent dispatches, %d child dispatches", len(rows), parent, inner)
}
