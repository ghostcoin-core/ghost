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

type createCase struct {
	name     string
	code     []byte
	gas      uint64
	prestate string
	nonce    uint64
	warm     bool
}

func createCases() []createCase {
	var rows []createCase
	one := []byte{0x60, 0x42, 0x5f, 0x53, 0x60, 1, 0x5f, 0xf3}
	revert := append(append([]byte{}, one[:7]...), 0xfd)
	banned := append([]byte{}, one...)
	banned[1] = 0xef
	value := []byte{0x34, 0x5f, 0x53, 0x60, 1, 0x5f, 0xf3}
	stop := []byte{0}
	undo := []byte{0x5f, 0x5f, 0xfd}
	// Output both the pushed address and the new return-buffer size.
	visible := []byte{0x5f, 0x52, 0x3d, 0x60, 32, 0x53, 0x60, 33, 0x5f, 0xf3}
	copyData := []byte{0x50, 0x3d, 0x5f, 0x5f, 0x3e, 0x3d, 0x5f, 0xf3}
	for _, kind := range []struct {
		name  string
		op    byte
		exact uint64
	}{
		{"plain", 0xf0, 32241}, {"salted", 0xf5, 32250},
	} {
		args := func(code []byte) []byte {
			if kind.op == 0xf5 {
				code = append(code, 0x7f)
				code = append(code, bytes.Repeat([]byte{0x78}, 32)...)
			}
			return code
		}
		add := func(name string, gas uint64, code []byte) *createCase {
			rows = append(rows, createCase{name: kind.name + name, gas: gas, code: code, nonce: 7})
			return &rows[len(rows)-1]
		}
		init := func(name string, gas uint64, input []byte, amount byte, suffix []byte) *createCase {
			var code []byte
			if len(input) > 0 {
				code = append(code, 0x5f+byte(len(input)))
				code = append(code, input...)
				code = append(code, 0x5f, 0x52)
			}
			code = append(args(code), 0x60, byte(len(input)), 0x60, 32-byte(len(input)), 0x60, amount, kind.op)
			return add(name, gas, append(code, suffix...))
		}
		init("Success", 60000, one, 17, visible)
		init("Endowment", 60000, value, 6, visible)
		init("Empty", 60000, nil, 0, visible)
		init("Stop", 60000, stop, 3, visible)
		init("Funded", 60000, one, 11, visible).prestate = "funded"
		init("Warm", 60000, one, 9, visible).warm = true
		init("Revert", 60000, revert, 17, copyData)
		init("RevertFunded", 60000, revert, 4, visible).prestate = "funded"
		init("Fault", 60000, []byte{0xfe}, 13, visible)
		init("Prefix", 60000, banned, 7, visible)
		init("DepositExact", kind.exact, one, 7, stop)
		init("DepositShort", kind.exact-1, one, 7, stop)
		init("Funds", 60000, one, 78, visible)
		init("Nonce", 60000, one, 5, visible).nonce = ^uint64(0)
		init("NonceCollision", 60000, one, 1, visible).prestate = "nonce"
		init("CodeCollision", 60000, one, 1, visible).prestate = "code"
		init("ParentRevert", 60000, one, 7, undo)
		init("ParentFault", 60000, one, 7, []byte{0xfe})
		init("BothRevert", 60000, revert, 0, undo)
		init("WarmRevert", 60000, one, 4, undo).warm = true
		init("TooShort", 31999, one, 0, stop)
		init("NoInitGas", kind.exact-219, one, 0, stop)
		init("PastEnd", 60000, one, 5, []byte{0x60, 1, 0x5f, 0x5f, 0x3e, 0})
		add("Underflow", 60000, []byte{0x5f, kind.op})
		add("OversizedInit", 60000, append(args(nil), 0x61, 0xc0, 1, 0x5f, 0x5f, kind.op, 0))
		add("Overflow", 60000, append(args(nil), 0x60, 1, 0x5f, 0x19, 0x5f, kind.op, 0))
		add("EmptyLargeOffset", 60000, append(args(nil), 0x5f, 0x5f, 0x19, 0x5f, kind.op, 0))
		add("Grow", 60000, append(args(nil), 0x60, 33, 0x60, 31, 0x5f, kind.op, 0))
	}
	return rows
}

type createTrace struct {
	*flowTrace
	creator, destination common.Address
	salt, child, reason  string
	dispatches           int
}

func (x *createTrace) CaptureState(pc uint64, op vm.OpCode, gas, cost uint64, scope *vm.ScopeContext, rData []byte, depth int, err error) {
	if depth == 1 && op == vm.CREATE2 && len(scope.Stack.Data()) >= 4 {
		x.salt = fmt.Sprintf("some %s", scope.Stack.Back(3).ToBig())
	}
	x.flowTrace.CaptureState(pc, op, gas, cost, scope, rData, depth, err)
}

func (x *createTrace) CaptureEnter(op vm.OpCode, from, to common.Address, input []byte, gas uint64, value *big.Int) {
	if from != x.creator || x.active != nil || x.child != "" || value == nil {
		x.t.Fatal("unexpected constructor")
	}
	kind := "plain"
	if op == vm.CREATE2 {
		kind = "salted"
	} else if op != vm.CREATE {
		x.t.Fatal("unexpected call")
	}
	x.destination = to
	x.active = &flowContact{gas: gas, request: fmt.Sprintf("⟨.%s,%s,%d,%s,%s⟩", kind, value, gas, flowBytes(input), x.salt)}
}

func creationExit(t *testing.T, err error) string {
	var invalid *vm.ErrInvalidOpCode
	switch {
	case err == nil:
		return "deployed"
	case errors.Is(err, vm.ErrExecutionReverted):
		return "reverted"
	case errors.Is(err, vm.ErrCodeStoreOutOfGas):
		return "unpaid"
	case errors.Is(err, vm.ErrInvalidCode):
		return "prefix"
	case errors.Is(err, vm.ErrMaxCodeSizeExceeded):
		return "oversized"
	case errors.Is(err, vm.ErrOutOfGas), errors.As(err, &invalid):
		return "exception"
	case errors.Is(err, vm.ErrInsufficientBalance):
		return "funds"
	case errors.Is(err, vm.ErrNonceUintOverflow):
		return "nonce"
	case errors.Is(err, vm.ErrContractAddressCollision):
		return "collision"
	default:
		t.Fatalf("unexpected creation error %v", err)
	}
	return ""
}

func (x *createTrace) CaptureExit(out []byte, used uint64, err error) {
	child := x.active
	if child == nil || used > child.gas {
		x.t.Fatal("invalid constructor gas")
	}
	x.reason = creationExit(x.t, err)
	x.dispatches = len(child.events)
	x.child = fmt.Sprintf("some ⟨%s,⟨.%s,%d,%s,%s⟩⟩", child.request, x.reason, child.gas-used, flowBytes(out), flowList(child.events))
	x.active = nil
}

func creationAccount(st *state.StateDB, address common.Address) string {
	if !st.Exist(address) {
		return "none"
	}
	return fmt.Sprintf("some ⟨%s,%d,%s⟩", st.GetBalance(address).ToBig(), st.GetNonce(address), flowBytes(st.GetCode(address)))
}

// Observe the address through a preliminary empty-target execution when
// the case needs a prefunded, occupied or prewarmed destination.
func observeCreation(t *testing.T, p createCase, known common.Address) (string, common.Address, int, int) {
	t.Helper()
	g := ghost.TestNetGenesis()
	sender, creator, miner := common.Address{0x15}, common.Address{0x16}, common.Address{0x17}
	var access types.AccessList
	if p.warm {
		access = append(access, types.AccessTuple{Address: known})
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
	st.SetNonce(creator, p.nonce)
	st.SetCode(creator, p.code)
	st.SetBalance(miner, uint256.NewInt(29))
	switch p.prestate {
	case "":
	case "funded":
		st.SetBalance(known, uint256.NewInt(41))
	case "nonce":
		st.SetNonce(known, 3)
	case "code":
		st.SetCode(known, []byte{0x60, 0x33, 0x00})
	default:
		t.Fatal("unknown creation prestate")
	}
	root, err := st.Commit(0, true)
	if err != nil {
		t.Fatal(err)
	}
	st = open(root)
	st.SetTxContext(tx.Hash(), 1)
	before := uint64(17000)
	pool := new(GasPool).AddGas(800000)
	header := &types.Header{Number: big.NewInt(257), ParentHash: flowHeaderValue(256), Difficulty: big.NewInt(37), BaseFee: big.NewInt(7), GasLimit: 817000, Time: g.Timestamp + 30}
	for _, transition := range []func() *uint64{
		g.Config.GetEIP2Transition, g.Config.GetEIP150Transition, g.Config.GetEIP161abcTransition,
		g.Config.GetEIP170Transition, g.Config.GetEIP2929Transition, g.Config.GetEIP3541Transition,
	} {
		if !g.Config.IsEnabled(transition, header.Number) {
			t.Fatal("creation fork disabled")
		}
	}
	if !g.Config.IsEnabled(g.Config.GetEIP3860Transition, header.Number) &&
		!g.Config.IsEnabledByTime(g.Config.GetEIP3860TransitionTime, &header.Time) {
		t.Fatal("init-code metering disabled")
	}
	ctx := NewEVMBlockContext(header, flowChain{}, &miner)
	tr := &createTrace{flowTrace: &flowTrace{t: t}, creator: creator, salt: "none"}
	evm := vm.NewEVM(ctx, NewEVMTxContext(msg), st, g.Config, vm.Config{Tracer: tr})
	receipt, err := applyTransaction(msg, g.Config, pool, st, header.Number, common.Hash{31: 73}, tx, &before, evm)
	if err != nil {
		t.Fatalf("%s: %v", p.name, err)
	}
	if evm.Cancelled() || tr.gas != p.gas || tr.limit != msg.GasLimit || len(tr.events) == 0 || tr.why == "" ||
		receipt.Type != tx.Type() || receipt.CumulativeGasUsed != before || receipt.TransactionIndex != 1 ||
		len(receipt.Logs) != 0 || receipt.ContractAddress != (common.Address{}) {
		t.Fatalf("bad outer frame %s", p.name)
	}
	if tr.child != "" && known != (common.Address{}) && known != tr.destination {
		t.Fatal("destination changed")
	}
	dest := tr.destination
	if tr.child == "" {
		dest = known
		tr.child = "none"
	}
	// Early refusal or charge failure may have no observed address.
	if dest == (common.Address{}) {
		dest = common.Address{0x18}
	}
	if dest == creator || dest == sender || dest == miner {
		t.Fatal("aliased creation fixture")
	}
	reason := "none"
	if tr.reason != "" || evm.CallErrorTemp != nil {
		status := creationExit(t, evm.CallErrorTemp)
		if tr.reason != "" && tr.reason != status {
			t.Fatal("child callback and opcode status differ")
		}
		reason = "some ." + status
	}
	warm := st.AddressInAccessList(dest)
	after, err := st.Commit(header.Number.Uint64(), true)
	if err != nil {
		t.Fatal(err)
	}
	read := open(after)
	old := open(root)
	if read.GetNonce(sender) != 1 || !bytes.Equal(read.GetCode(creator), p.code) {
		t.Fatal("sender nonce or creator code")
	}
	state := fmt.Sprintf("⟨%s,%d,%s,%t⟩", read.GetBalance(creator).ToBig(), read.GetNonce(creator), creationAccount(read, dest), warm)
	setup := fmt.Sprintf("⟨%s,%d,%s,%s⟩", dest.Big(), old.GetNonce(creator), old.GetBalance(creator).ToBig(), creationAccount(old, dest))
	if old.Error() != nil || read.Error() != nil {
		t.Fatal("creation readback")
	}
	result := fmt.Sprintf("⟨.%s,%d,%d,%s,%t,%d,%d,%d,%d,%s,%s,%s,%s,%s⟩", tr.why, tr.left, tr.counter,
		flowBytes(tr.out), receipt.Status == types.ReceiptStatusSuccessful, receipt.GasUsed,
		receipt.CumulativeGasUsed, tr.rest, pool.Gas(), read.GetBalance(sender).ToBig(), read.GetBalance(miner).ToBig(), state, reason, tr.child)
	row := fmt.Sprintf("  ⟨%q,%s,%s,%t,%d,%d,\n    %s,\n    %s⟩", p.name, flowBytes(p.code), setup, p.warm, p.gas, intrinsic, flowList(tr.events), result)
	return row, dest, len(tr.events), tr.dispatches
}

// Large runtime outputs are checked byte-for-byte here. The projected
// settlement consumes only the length and a non-banned first byte.
func observeLimit(t *testing.T, op vm.OpCode, size, gas uint64) string {
	t.Helper()
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	st, err := state.New(types.EmptyRootHash, state.NewDatabase(db), nil)
	if err != nil {
		t.Fatal(err)
	}
	creator, miner := common.Address{0x16}, common.Address{0x17}
	st.SetBalance(creator, uint256.NewInt(77))
	st.SetNonce(creator, 7)
	g := ghost.TestNetGenesis()
	header := &types.Header{Number: big.NewInt(257), ParentHash: flowHeaderValue(256), Difficulty: big.NewInt(37), BaseFee: big.NewInt(7), GasLimit: 8170000, Time: g.Timestamp + 30}
	ctx := NewEVMBlockContext(header, flowChain{}, &miner)
	evm := vm.NewEVM(ctx, vm.TxContext{Origin: creator, GasPrice: big.NewInt(11)}, st, g.Config, vm.Config{})
	init := []byte{0x61, byte(size >> 8), byte(size), 0x5f, 0xf3}
	var output []byte
	var dest common.Address
	var left uint64
	kind := "plain"
	if op == vm.CREATE {
		output, dest, left, err = evm.Create(vm.AccountRef(creator), init, gas, new(uint256.Int))
	} else {
		kind = "salted"
		output, dest, left, err = evm.Create2(vm.AccountRef(creator), init, gas, new(uint256.Int), uint256.NewInt(5))
	}
	stored := st.GetCode(dest)
	if !bytes.Equal(output, make([]byte, size)) || !bytes.Equal(stored, make([]byte, len(stored))) || st.Error() != nil {
		t.Fatal("runtime size comparison")
	}
	return fmt.Sprintf("  ⟨.%s,%d,%d,⟨.%s,%d,%d,%d,%d,%t,%t⟩⟩", kind, size, gas,
		creationExit(t, err), left, len(stored), st.GetNonce(dest), st.GetNonce(creator), st.AddressInAccessList(dest), st.Exist(dest))
}

func TestVMCreateProjection(t *testing.T) {
	var rows []string
	count, children := 0, 0
	for _, p := range createCases() {
		var dest common.Address
		if p.prestate != "" || p.warm {
			probe := p
			probe.prestate = ""
			probe.warm = false
			_, dest, _, _ = observeCreation(t, probe, common.Address{})
			if dest == (common.Address{0x18}) {
				t.Fatal("unobserved probe destination")
			}
		}
		row, _, events, steps := observeCreation(t, p, dest)
		rows = append(rows, row)
		count += events
		children += steps
	}
	src := "-- Generated by the pinned core processor and VM.\nimport CreateLimit\n\nnamespace Ghost.VMCreate\n\n"
	names := []string{"plainInit", "plainExit", "saltedInit", "saltedExit"}
	if len(rows) != 14*len(names) {
		t.Fatal("review creation groups")
	}
	for i, name := range names {
		src += "def " + name + " : List Trial := [\n" + strings.Join(rows[14*i:14*(i+1)], ",\n") + "\n]\n\n"
	}
	src += "def observed := " + strings.Join(names, " ++ ") + "\n\n"
	var limits []string
	for _, op := range []vm.OpCode{vm.CREATE, vm.CREATE2} {
		limits = append(limits, observeLimit(t, op, 24575, 5000000), observeLimit(t, op, 24576, 4918661),
			observeLimit(t, op, 24576, 4918660), observeLimit(t, op, 24577, 5000000))
	}
	src += "def limits : List LimitTrial := [\n" + strings.Join(limits, ",\n") + "\n]\n\nend Ghost.VMCreate\n"
	if err := os.WriteFile(os.Getenv("GHOST_VM_CREATE"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	t.Logf("%d creation frames, %d parent dispatches, %d constructor dispatches, %d code limit cases", len(rows), count, children, len(limits))
}
