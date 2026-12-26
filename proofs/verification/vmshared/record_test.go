// Compiled in the pinned core package together with the vmflow overlay.
package core

import (
	"bytes"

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

type sharedCase struct {
	name        string
	code, guest []byte
	gas, amount uint64
	warm        bool
}

func sharedCases() []sharedCase {
	var rows []sharedCase
	join := func(items ...[]byte) []byte {
		var ret []byte
		for _, item := range items {
			ret = append(ret, item...)
		}
		return ret
	}
	clear := []byte{0x5f, 0x5f, 0x55}
	restore := []byte{0x60, 9, 0x5f, 0x55}
	clearOne := []byte{0x5f, 0x60, 1, 0x55}
	// Before calling, the contract has cleared slot zero, set a transient
	// value, staged two input bytes and written its own indexed log.
	earlier := []byte{0x60, 32, 0x5f, 0x5d, 0x60, 0x42, 0x5f, 0x53, 0x60, 0x43, 0x60, 1, 0x53,
		0x60, 11, 0x60, 2, 0x5f, 0xa1}
	early := join(clear, earlier)
	// Distinguish the account that runs the code, its caller, its value,
	// code length, input and reads that depend on the parent's writes.
	trace := []byte{0x30, 0x33, 0x34, 0x38, 0x36, 0x5f, 0x35, 0x5f, 0x5c, 0x5f, 0x54, 0x60, 1, 0x54}
	// Log the child caller and value with two data bytes, using fresh memory.
	note := []byte{0x60, 0x67, 0x5f, 0x53, 0x34, 0x33, 0x60, 2, 0x5f, 0xa2}
	overwrite := []byte{0x60, 99, 0x5f, 0x5d, 0x5f, 0x5c, 0x60, 2, 0x55}
	response := []byte{0x60, 2, 0x5f, 0xf3}
	reject := []byte{0x60, 2, 0x5f, 0xfd}
	empty := []byte{0}
	abort := []byte{0xfe}
	normal := []byte{0x50, 0x5f, 0x54, 0x5f, 0x5c, 0x60, 1, 0x54, 0x60, 2, 0x54, 0x3d,
		0x60, 4, 0x5f, 0xa0, 0x60, 4, 0x5f, 0xf3}
	edited := join(restore, clearOne, overwrite, note)
	full := join(edited, response)
	// Each adjacent pair differs only in the invocation mode and whether
	// the value comes from the caller or an explicit operand.
	both := func(label string, amount uint64, value byte, warm bool, code, tail []byte, gas uint64, call, delegate uint16) {
		for _, isDelegate := range []bool{false, true} {
			op, request, name := byte(vm.CALLCODE), call, "code"
			args := []byte{0x60, 4, 0x5f, 0x60, 2, 0x5f}
			if isDelegate {
				op, request, name = byte(vm.DELEGATECALL), delegate, "delegate"
			} else {
				args = append(args, 0x60, value)
			}
			args = append(args, 0x61, 0x10, 0x31, 0x61, byte(request>>8), byte(request), op)
			ending := tail
			if ending == nil {
				// JUMPI consumes the child's flag. Failure reverts, success reads
				// the shared words in the parent and publishes another log.
				ending = join([]byte{0x60, byte(len(early) + len(args) + 6), 0x57, 0x5f, 0x5f, 0xfd, 0x5b}, normal[1:])
			}
			rows = append(rows, sharedCase{name + label, join(early, args, ending), code, gas, amount, warm})
		}
	}
	pair := func(label string, amount uint64, value byte, warm bool, code, tail []byte) {
		both(label, amount, value, warm, code, tail, 95000, 55000, 55000)
	}
	pair("Zero", 0, 0, false, empty, normal)
	pair("Context", 5, 82, false, join(trace, note, response), normal)
	pair("Echo", 6, 0, true, join(trace, []byte{0x36, 0x5f, 0x5f, 0x37}, response), normal)
	pair("WriteValue", 0, 77, true, join(trace, []byte{0x34, 0x60, 2, 0x55}, note, response), normal)
	pair("Restore", 5, 2, false, full, normal)
	pair("RestoreWarm", 5, 1, true, full, join(clear, normal))
	pair("Rewrite", 2, 0, true, join(restore, clear, restore, clearOne, clearOne, note, response), normal)
	pair("Recreate", 3, 11, false, join(overwrite, []byte{0x5f, 0x60, 2, 0x55}, note, response), normal)
	pair("Revert", 7, 84, false, join(edited, reject), normal)
	pair("Invalid", 8, 0, true, join(edited, abort), join(restore, normal))
	both("Sentry", 6, 1, false, clear, normal, 45000, 4, 2304)
	both("SentryPaid", 6, 1, false, clear, normal, 45000, 5, 2305)
	pair("OuterRevert", 3, 10, false, full, reject)
	pair("OuterAbort", 7, 21, true, full, abort)
	pair("BothRevert", 1, 35, true, join(edited, reject), reject)
	pair("Bounds", 9, 5, false, full, []byte{0x60, 3, 0x5f, 0x5f, 0x3e})
	pair("FlagSuccess", 6, 3, true, full, nil)
	pair("FlagFailure", 4, 1, false, join(edited, reject), nil)
	pair("BadDestination", 2, 5, false, join(clear, []byte{0x60, 7, 0x56, 0x60, 0x5b, 0}), normal)
	both("Capped", 15, 1, false, join(restore, note, response), normal, 32000, 65535, 65535)
	return rows
}

type sharedTrace struct {
	*statefulTrace
	sender                   common.Address
	source                   []byte
	scope, entry, exit, done string
}

func (x *sharedTrace) observe() string {
	next, ids := x.state.SharedCallRevisions()
	var live []string
	for _, id := range ids {
		live = append(live, fmt.Sprint(id))
	}
	return fmt.Sprintf("⟨%s,⟨%d,%s⟩⟩", x.state.GetBalance(x.sender).ToBig(), next, flowList(live))
}

func (x *sharedTrace) CaptureState(pc uint64, op vm.OpCode, gas, cost uint64, scope *vm.ScopeContext, rData []byte, depth int, err error) {
	if depth == 2 {
		c := scope.Contract
		if c.CodeAddr == nil || c.Value() == nil || !bytes.Equal(c.Code, x.source) {
			x.t.Fatal("missing child code or value")
		}
		context := fmt.Sprintf("⟨%s,%s,%s,%s⟩", c.Address().Big(), c.Caller().Big(), c.Value().ToBig(), c.CodeAddr.Big())
		if x.scope != "" && x.scope != context {
			x.t.Fatal("unexpected context change")
		}
		x.scope = context
	}
	x.statefulTrace.CaptureState(pc, op, gas, cost, scope, rData, depth, err)
}

func (x *sharedTrace) CaptureEnter(op vm.OpCode, from, to common.Address, input []byte, gas uint64, value *big.Int) {
	if x.entered != "" || from != statefulParent || to != statefulChild || (op != vm.CALLCODE && op != vm.DELEGATECALL) {
		x.t.Fatal("unexpected shared code execution")
	}
	x.flowTrace.CaptureEnter(op, from, to, input, gas, value)
	x.entered = x.snapshot()
	x.entry = x.observe()
	x.cut = len(x.events) - 1
}

func (x *sharedTrace) CaptureExit(out []byte, used uint64, err error) {
	x.statefulTrace.CaptureExit(out, used, err)
	x.exit = x.observe()
}

func (x *sharedTrace) CaptureEnd(out []byte, used uint64, err error) {
	x.statefulTrace.CaptureEnd(out, used, err)
	x.done = x.observe()
}

func observeShared(t *testing.T, p sharedCase) (string, int, int) {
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
	msg := &Message{From: sender, To: &creator, Value: new(big.Int).SetUint64(p.amount), GasPrice: big.NewInt(11),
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

	tr := &sharedTrace{statefulTrace: &statefulTrace{flowTrace: &flowTrace{t: t}, state: st}, source: p.guest, sender: sender}
	prior := tr.observe()
	evm := vm.NewEVM(ctx, NewEVMTxContext(msg), st, g.Config, vm.Config{Tracer: tr})
	receipt, err := applyTransaction(msg, g.Config, pool, st, header.Number, block, tx, &before, evm)
	if err != nil {
		t.Fatalf("%s: %v", p.name, err)
	}

	if evm.Cancelled() || tr.gas != p.gas || tr.limit != msg.GasLimit || tr.cut < 1 ||
		tr.why == "" || tr.scope == "" || tr.entry == "" || tr.exit == "" || tr.done == "" || len(tr.contacts) != 1 || tr.memory == "" || tr.final == "" ||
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
	result = fmt.Sprintf("⟨%s,%s,%s,%s,%s,%s⟩", result, tr.scope, prior, tr.entry, tr.exit, tr.done)
	row := fmt.Sprintf("  ⟨%q,%s,%s,%d,%t,%d,%d,⟨%d,%d,%d⟩,%s,%s⟩", p.name, flowBytes(p.code), flowBytes(p.guest), p.amount,
		p.warm, p.gas, intrinsic, tr.cut, tr.children-1, len(tr.events)-tr.cut-2, flowList(tr.events), result)
	return row, len(tr.events), tr.children
}

func TestVMSharedProjection(t *testing.T) {
	var rows []string
	var parent, inner int
	for _, p := range sharedCases() {
		row, events, children := observeShared(t, p)
		rows = append(rows, row)
		parent += events
		inner += children
	}
	src := "-- Generated by the pinned core processor and VM.\nimport SharedTrials\n\nnamespace Ghost.VMShared\n\n"
	names := []string{"identityCalls", "rewriteCalls", "failedChildren", "failedParents", "branchCalls"}
	if len(rows) != 8*len(names) {
		t.Fatal("review fixture groups")
	}
	for i, name := range names {
		src += "def " + name + " : List Trial := [\n" + strings.Join(rows[8*i:8*(i+1)], ",\n") + "\n]\n\n"
	}
	src += "def observed := " + strings.Join(names, " ++ ") + "\n\nend Ghost.VMShared\n"
	if err := os.WriteFile(os.Getenv("GHOST_VM_SHARED"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	t.Logf("%d shared transactions, %d parent dispatches, %d child dispatches", len(rows), parent, inner)
}
