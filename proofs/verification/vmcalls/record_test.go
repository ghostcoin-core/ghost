// Installed only in a private core/vm test overlay with the vmstack fixture.
package vm

import (
	"bytes"
	"fmt"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/holiman/uint256"
)

type callCase struct {
	op                           OpCode
	exit                         OpCode
	depth                        int
	amount                       uint64
	warm, poor, readOnly, frozen bool
	missing, empty, stipend      bool
	nested                       OpCode
}

func callAddress(n int64) common.Address { return common.BigToAddress(big.NewInt(n)) }
func callHash(n int64) common.Hash       { return common.BigToHash(big.NewInt(n)) }

func callProgram(exit, nested OpCode, writes bool) []byte {
	code := []byte{byte(JUMPDEST)}
	if writes {
		code = append(code,
			byte(PUSH0), byte(PUSH1), 1, byte(SSTORE),
			byte(PUSH1), 17, byte(PUSH1), 2, byte(TSTORE),
			byte(PUSH0), byte(PUSH0), byte(LOG0))
	}
	if nested != STOP {
		// Zero-value CALL to a distinct ordinary contract, forwarding 50000.
		code = append(code, byte(PUSH0), byte(PUSH0), byte(PUSH0), byte(PUSH0), byte(PUSH0),
			byte(PUSH3), 0x12, 0x34, 0x57, byte(PUSH2), 0xc3, 0x50, byte(CALL), byte(POP))
	}
	return append(code,
		byte(PUSH1), 0xab, byte(PUSH0), byte(MSTORE8),
		byte(PUSH1), 0xcd, byte(PUSH1), 1, byte(MSTORE8),
		byte(PUSH1), 2, byte(PUSH0), byte(exit))
}

// Each activation starts at JUMPDEST. The initial and pre-burn residual
// gas are observations from its own Contract, independent of the refund
// credited to the invoking frame.
type observedCall struct {
	c           *Contract
	context     string
	initial     uint64
	input, data []byte
	exit        string
}

func callFrame(in *EVMInterpreter, c *Contract) string {
	return fmt.Sprintf("⟨%d,%s,%s,%s,%t,%t⟩", in.evm.depth, c.Address().Big(), c.Caller().Big(), c.Value().ToBig(), in.readOnly, c.frozen)
}

func (test callCase) run(t *testing.T) string {
	t.Helper()
	f := newVMStackFixture(t)
	db, in := f.state, f.in
	target, next := callAddress(0x123456), callAddress(0x123457)
	active := target
	if test.op == CALLCODE || test.op == DELEGATECALL {
		active = f.self
	}
	balance := uint64(100)
	if test.poor {
		balance = 1
	}
	db.SetBalance(f.self, uint256.NewInt(balance))
	readOnly := test.op == STATICCALL || test.readOnly
	// A static exceptional child attempts a write and stops on write protection.
	writes := (!readOnly || test.exit == INVALID) && !test.stipend
	if !test.missing {
		db.CreateAccount(target)
		if !test.empty {
			db.SetCode(target, callProgram(test.exit, test.nested, writes))
			db.SetState(active, callHash(1), callHash(9))
		}
	}
	if test.nested != STOP {
		db.CreateAccount(next)
		db.SetCode(next, callProgram(test.nested, STOP, true))
		db.SetState(next, callHash(1), callHash(9))
	}
	db.Finalise(false)
	db.Prepare(true, true, f.sender, common.Address{}, &f.self, nil, nil)
	if test.warm {
		db.AddAddressToAccessList(target)
	}
	db.AddRefund(11)
	db.AddLog(&types.Log{Address: f.self})
	db.SetTransientState(active, callHash(2), callHash(8))
	snapshot := db.Snapshot()
	slot := func(addr common.Address) string {
		_, warm := db.SlotInAccessList(addr, callHash(1))
		return fmt.Sprintf("⟨%s,%s,%t⟩", db.GetState(addr, callHash(1)).Big(), db.GetTransientState(addr, callHash(2)).Big(), warm)
	}
	observe := func() string {
		return fmt.Sprintf("⟨%s,%s,%t,%t,%s,%s,%t,%d,%d⟩", db.GetBalance(f.self).ToBig(), db.GetBalance(target).ToBig(),
			db.Exist(target), db.AddressInAccessList(target), slot(active), slot(next), db.AddressInAccessList(next), db.GetRefund(), len(db.Logs()))
	}
	before := observe()
	hasCode := db.GetCodeSize(target) > 0
	permitted := in.evm.frozenCallAllowed(target)
	values := test.op == CALL || test.op == CALLCODE
	payable := in.evm.Context.CanTransfer(db, f.self, uint256.NewInt(test.amount))
	site := fmt.Sprintf("⟨%t,false,%t,%t,%t⟩", permitted, payable, db.Exist(target), hasCode)
	env := fmt.Sprintf("⟨%t,%t⟩", db.AddressInAccessList(target), db.Empty(target))
	request := uint64(80000)
	if test.stipend {
		request = 0
	}
	if test.warm {
		request = 500000
	} // Exercises the 63/64 cap.
	args := []uint64{request, 0x123456}
	if values {
		args = append(args, test.amount)
	}
	size := uint64(4)
	if test.warm {
		size = 1
	}
	if test.stipend {
		size = 0
	}
	args = append(args, 0, 2, 1, size)
	// Seed a nonzero output tail. Keep a sentinel below all the operands.
	program := []byte{byte(PUSH1), 90, byte(PUSH0), byte(MSTORE8), byte(PUSH1), 91, byte(PUSH1), 3, byte(MSTORE8), byte(PUSH1), 44}
	for i := len(args) - 1; i >= 0; i-- {
		v := args[i]
		program = append(program, byte(PUSH3), byte(v>>16), byte(v>>8), byte(v))
	}
	program = append(program, byte(JUMPDEST), byte(test.op), byte(STOP))
	c := NewContract(AccountRef(f.sender), AccountRef(f.self), uint256.NewInt(11), 160000)
	c.SetCallCode(&f.self, common.Hash{}, program)
	c.frozen = test.frozen
	base := in.table
	local := *base
	in.table = &local
	defer func() { in.table = base }()
	var p, child, grand observedCall
	var charged, returned string
	var initial []byte
	mark := *base[JUMPDEST]
	originalMark := mark.execute
	mark.execute = func(pc *uint64, in *EVMInterpreter, s *ScopeContext) ([]byte, error) {
		if s.Contract == c {
			if p.c != nil || s.Stack.len() != len(args)+1 || s.Memory.Len() != 32 || s.Memory.lastGasCost != 3 {
				t.Fatal("bad parent prefix")
			}
			for i, v := range args {
				if !s.Stack.Back(i).Eq(uint256.NewInt(v)) {
					t.Fatal("unexpected argument")
				}
			}
			p = observedCall{c: c, context: callFrame(in, c), initial: c.Gas}
			initial = bytes.Clone(s.Memory.store)
		} else {
			frame := &child
			if in.evm.depth == test.depth+2 {
				frame = &grand
			}
			if frame.c != nil || *pc != 0 {
				t.Fatal("unexpected child entry")
			}
			*frame = observedCall{c: s.Contract, context: callFrame(in, s.Contract), initial: s.Contract.Gas + mark.constantGas, input: bytes.Clone(s.Contract.Input)}
		}
		return originalMark(pc, in, s)
	}
	local[JUMPDEST] = &mark

	for _, op := range []OpCode{RETURN, REVERT, INVALID, SSTORE} {
		item := *base[op]
		original := item.execute
		item.execute = func(pc *uint64, in *EVMInterpreter, s *ScopeContext) ([]byte, error) {
			data, err := original(pc, in, s)
			if err != nil {
				frame := &child
				if s.Contract == grand.c {
					frame = &grand
				}
				if s.Contract != frame.c {
					t.Fatal("terminal operation in unknown frame")
				}
				switch err {
				case errStopToken:
					frame.exit = ".success"
				case ErrExecutionReverted:
					frame.exit = ".revert"
				default:
					frame.exit = ".exception"
				}
				frame.data = bytes.Clone(data)
			}
			return data, err
		}
		local[op] = &item
	}
	for _, op := range []OpCode{CALL, CALLCODE, DELEGATECALL, STATICCALL} {
		item := *base[op]
		original := item.execute
		item.execute = func(pc *uint64, in *EVMInterpreter, s *ScopeContext) ([]byte, error) {
			if s.Contract == c {
				if charged != "" || op != test.op || !db.AddressInAccessList(target) {
					t.Fatal("bad parent charge")
				}
				charged = fmt.Sprintf("⟨.enter,%d,⟨%d,%d⟩,%d⟩", c.Gas, s.Memory.Len(), s.Memory.lastGasCost, in.evm.CallGasTemp)
			}
			start := *pc
			data, err := original(pc, in, s)
			if err != nil {
				returned = "none"
				return data, err
			}
			if *pc != start || !bytes.Equal(data, in.returnData) {
				t.Fatal("call result or program counter mismatch")
			}
			if s.Contract == c {
				if s.Stack.len() != 2 || !s.Stack.Back(1).Eq(uint256.NewInt(44)) || p.context != callFrame(in, c) {
					t.Fatal("caller not restored")
				}
				returned = fmt.Sprintf("some ⟨%d,%s,%s,%s⟩", c.Gas, s.Stack.peek().ToBig(), vmStackList(s.Memory.store), vmStackList(in.returnData))
			} else {
				if s.Contract != child.c || grand.c == nil || s.Stack.len() != 1 || s.Stack.peek().IsZero() != (test.nested != RETURN) || !bytes.Equal(data, grand.data) {
					t.Fatal("unexpected nested call result")
				}
			}
			return data, err
		}
		local[op] = &item
	}
	in.evm.depth = test.depth - 1
	_, err := in.Run(c, nil, test.readOnly)
	if charged == "" || returned == "" || in.evm.depth != test.depth-1 || in.readOnly {
		t.Fatalf("call did not finish as expected: %v", err)
	}
	route := ""
	switch {
	case err == ErrFrozenCallTarget:
		route = ".stop .frozenTarget"
	case err == ErrWriteProtection:
		route = ".stop .writeProtection"
	case err != nil:
		t.Fatalf("unexpected parent error: %v", err)
	case child.c != nil:
		route = ".entered " + child.context
	case in.evm.CallErrorTemp == ErrDepth:
		route = ".refused .depth"
	case in.evm.CallErrorTemp == ErrInsufficientBalance:
		route = ".refused .funds"
	case in.evm.CallErrorTemp != nil:
		t.Fatalf("unexpected child error: %v", in.evm.CallErrorTemp)
	case test.missing && !db.Exist(target):
		route = ".missing"
	case !hasCode:
		route = ".noCode"
	default:
		t.Fatal("missing child")
	}
	sub := "none"
	if grand.c != nil {
		if grand.exit == "" || grand.initial != 50000 || grand.c.Address() != next || len(grand.input) != 0 {
			t.Fatal("unexpected grandchild")
		}
		sub = "some " + grand.exit
	}
	input := "none"
	exit := "⟨.success,0,[]⟩"
	if child.c != nil {
		if child.exit == "" || (grand.c != nil) != (test.nested != STOP) {
			t.Fatalf("missing child exit: %v", in.evm.CallErrorTemp)
		}
		input = fmt.Sprintf("some (%d,%s)", child.initial, vmStackList(child.input))
		exit = fmt.Sprintf("⟨%s,%d,%s⟩", child.exit, child.c.Gas, vmStackList(child.data))
	}
	after := observe()
	count := db.Snapshot() - snapshot - 1
	db.RevertToSnapshot(snapshot)
	if observe() != before {
		t.Fatal("parent rollback failed")
	}
	kind := map[OpCode]string{CALL: "call", CALLCODE: "callCode", DELEGATECALL: "delegate", STATICCALL: "static"}[test.op]
	return fmt.Sprintf("⟨.%s,%s,%s,%s,%s,%d,%s,%s,%s,%s,%s,%s,%t,%s,%s,%d,%s⟩",
		kind, p.context, site, vmStackList(args), env, p.initial, vmStackList(initial), charged, route, input, exit, returned, writes, sub, before, count, after)
}

func TestVMCallsProjection(t *testing.T) {
	path := os.Getenv("GHOST_VM_CALLS")
	if path == "" {
		t.Skip("projection disabled")
	}
	var rows []string
	for _, op := range []OpCode{CALL, CALLCODE, DELEGATECALL, STATICCALL} {
		value := uint64(0)
		if op == CALL || op == CALLCODE {
			value = 7
		}
		base := callCase{op: op, amount: value, exit: RETURN, depth: 1}
		cases := []callCase{base}
		for _, exit := range []OpCode{REVERT, INVALID} {
			test := base
			test.exit = exit
			cases = append(cases, test)
		}
		test := base
		test.depth = 1024
		test.warm = true
		cases = append(cases, test)
		test.depth = 1025
		cases = append(cases, test)
		test = base
		test.readOnly = true
		cases = append(cases, test)
		if value > 0 {
			test = base
			test.poor = true
			cases = append(cases, test)
			test = base
			test.stipend = true
			cases = append(cases, test)
		}
		if op == CALL || op == STATICCALL {
			test = base
			test.frozen = true
			cases = append(cases, test)
		}
		if op == CALL {
			test = base
			test.missing = true
			cases = append(cases, test)
			test.amount = 0
			cases = append(cases, test)
			test.missing = false
			test.empty = true
			cases = append(cases, test)
		}
		if op != STATICCALL {
			for _, pair := range [][2]OpCode{{RETURN, RETURN}, {REVERT, RETURN}, {RETURN, REVERT}, {INVALID, RETURN}} {
				test = base
				test.exit = pair[0]
				test.nested = pair[1]
				cases = append(cases, test)
			}
		}
		for _, test := range cases {

			rows = append(rows, test.run(t))
		}
	}
	stores := storeRows(t)
	source := "-- Compiled Ghost interpreter and StateDB observations.\nimport CallFixture\n\nnamespace Ghost.VMCalls\n\ndef observed : List Observation := [\n  " +
		strings.Join(rows, ",\n  ") + "\n]\n\ndef stores : List StoreObservation := [\n  " + strings.Join(stores, ",\n  ") + "\n]\n\nend Ghost.VMCalls\n"
	if err := os.WriteFile(path, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	t.Logf("Recorded %d funded calls with parent rollback and %d storage charges", len(rows), len(stores))
}

// Record both sides of the original dynamic callback and require the
// interpreter to charge, execute or stop on the recorded operation.
func collectStore(t *testing.T, original int64, warm bool, gas uint64, values []byte) []string {
	t.Helper()
	f := newVMStackFixture(t)
	db, in, key := f.state, f.in, callHash(1)
	db.SetState(f.self, key, callHash(original))
	db.Finalise(false)
	db.Prepare(true, true, f.sender, common.Address{}, &f.self, nil, nil)
	if warm {
		db.AddSlotToAccessList(f.self, key)
	}
	db.AddRefund(11)
	snap := db.Snapshot()
	var code []byte
	for _, v := range values {
		code = append(code, byte(PUSH1), v, byte(PUSH1), 1, byte(SSTORE))
	}
	code = append(code, byte(STOP))
	table := *in.table
	saved := in.table
	in.table = &table
	defer func() { in.table = saved }()
	entry := *table[SSTORE]
	table[SSTORE] = &entry
	base, apply := entry.dynamicGas, entry.execute
	var rows []string
	var available, fee uint64
	var stop bool
	completed := 0
	entry.dynamicGas = func(e *EVM, c *Contract, s *Stack, m *Memory, size uint64) (uint64, error) {
		orig, before, credit := db.GetCommittedState(f.self, key), db.GetState(f.self, key), db.GetRefund()
		_, hadSlot := db.SlotInAccessList(f.self, key)
		if orig != callHash(original) || s.len() != 2 || !s.peek().Eq(uint256.NewInt(1)) || completed != len(rows) {
			t.Fatal("wrong store operands")
		}
		value := s.Back(1).ToBig()
		available = c.Gas
		cost, err := base(e, c, s, m, size)
		fee = cost
		_, hasSlot := db.SlotInAccessList(f.self, key)
		quoted := fmt.Sprintf("some %d", cost)
		if err != nil {
			quoted = "none"
		}
		stop = err != nil || cost > available
		rows = append(rows, fmt.Sprintf("⟨%d,%s,%s,%s,%t,%d,%s,%d,%t,%t⟩", available, orig.Big(), before.Big(), value, hadSlot, credit, quoted, db.GetRefund(), hasSlot, !stop))
		return cost, err
	}
	entry.execute = func(pc *uint64, in *EVMInterpreter, s *ScopeContext) ([]byte, error) {
		if stop || s.Contract.Gas+fee != available {
			t.Fatal("wrong storage debit")
		}
		result, err := apply(pc, in, s)
		if err != nil || db.GetState(f.self, key) != callHash(int64(values[completed])) {
			t.Fatal("store did not commit")
		}
		completed++
		return result, err
	}
	c := NewContract(AccountRef(f.sender), AccountRef(f.self), new(uint256.Int), gas+2*table[PUSH1].constantGas)
	c.SetCallCode(&f.self, common.Hash{}, code)
	_, err := in.Run(c, nil, false)
	if len(rows) != len(values) || (stop && (err != ErrOutOfGas || completed != len(values)-1)) || (!stop && (err != nil || completed != len(values))) {
		t.Fatalf("storage execution: %v", err)
	}
	db.RevertToSnapshot(snap)
	_, warmed := db.SlotInAccessList(f.self, key)
	if db.GetState(f.self, key) != callHash(original) || db.GetRefund() != 11 || warmed != warm {
		t.Fatal("failed store rollback")
	}
	return rows
}

func storeRows(t *testing.T) []string {
	var rows []string
	for _, original := range []int64{0, 9} {
		for _, warm := range []bool{false, true} {
			for _, values := range [][]byte{{0, 8, 9, 0, 9, 8, 8, 0}, {8, 0, 0, 9, 7, 9, 0, 8}} {
				rows = append(rows, collectStore(t, original, warm, 160000, values)...)
			}
			for _, limit := range []uint64{2300, 2301, 2899, 2900, 4999, 5000, 19999, 20000, 22099, 22100} {
				value := byte(0)
				if original == 0 {
					value = 8
				}
				rows = append(rows, collectStore(t, original, warm, limit, []byte{value})...)
			}
		}
	}
	return rows
}
