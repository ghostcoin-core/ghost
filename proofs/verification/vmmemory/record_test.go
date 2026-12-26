// Installed together with the stack fixture as temporary Go test overlays.
package vm

import (
	"bytes"
	"fmt"
	"math"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/holiman/uint256"
)

type memWords []*big.Int

func memArgs(xs ...uint64) memWords {
	var a memWords
	for _, x := range xs {
		a = append(a, new(big.Int).SetUint64(x))
	}
	return a
}

func (a memWords) large(i int, n uint) memWords {
	a[i] = new(big.Int).Lsh(big.NewInt(1), n)
	return a
}

type memBatch struct {
	*vmStackFixture
	rows                                   []string
	entered, overflow, empty, changedCache int
}

const memTarget uint64 = 0x123456

// The prefix initializes memory and the stack using real instructions.
// Capture the state immediately before and after the interpreter's charge.
// Stop just as the selected handler would start. Neither the size nor the
// dynamic price callback is wrapped.
func (f *memBatch) test(op OpCode, a memWords, warm, empty bool, initial, budget uint64) uint64 {
	f.Helper()
	snap := f.state.Snapshot()
	defer f.state.RevertToSnapshot(snap)
	addr := common.BigToAddress(new(big.Int).SetUint64(memTarget))
	if warm {
		f.state.AddAddressToAccessList(addr)
	}
	if !empty {
		f.state.SetNonce(addr, 1)
	}
	if f.state.AddressInAccessList(addr) != warm || f.state.Empty(addr) != empty {
		f.Fatal("address context")
	}
	base := f.in.table
	entry := base[op]
	if entry.memorySize == nil || len(a) != entry.minStack {
		f.Fatalf("wrong inputs to %s", op)
	}
	var code []byte
	var prefix, cache uint64
	emit := func(op OpCode) {
		code = append(code, byte(op))
		prefix += base[op].constantGas
	}
	push := func(v *big.Int) {
		payload := v.Bytes()
		if len(payload) > 32 {
			f.Fatal("non-word input")
		}
		emit(PUSH0 + OpCode(len(payload)))
		code = append(code, payload...)
	}
	if initial != 0 {
		if initial > 4096 || initial%32 != 0 {
			f.Fatal("unsupported fixture size")
		}
		push(big.NewInt(0x5a))
		push(new(big.Int).SetUint64(initial - 1))
		emit(MSTORE8)
		words := initial / 32
		cache = 3*words + words*words/512
		prefix += cache
	}
	var args []string
	for i := len(a) - 1; i >= 0; i-- {
		push(a[i])
	}
	for _, v := range a {
		args = append(args, v.String())
	}
	emit(JUMPDEST)
	target := uint64(len(code))
	code = append(code, byte(op))
	c := NewContract(AccountRef(f.sender), AccountRef(f.self), new(uint256.Int), budget+prefix)
	c.SetCallCode(&f.self, common.Hash{}, code)

	local := *base
	seen, arrived := false, false
	var memory *Memory
	marker := *base[JUMPDEST]
	mark := marker.execute
	marker.execute = func(pc *uint64, in *EVMInterpreter, s *ScopeContext) ([]byte, error) {
		if *pc+1 != target || c.Gas != budget || s.Stack.len() != len(a) || uint64(s.Memory.Len()) != initial || s.Memory.lastGasCost != cache {
			f.Fatalf("bad initial state for %s", op)
		}
		for i, v := range a {
			if s.Stack.Back(i).ToBig().Cmp(v) != 0 {
				f.Fatal("wrong input order")
			}
		}
		memory, seen = s.Memory, true
		return mark(pc, in, s)
	}
	local[JUMPDEST] = &marker
	execute := *entry
	first := execute.execute
	execute.execute = func(pc *uint64, in *EVMInterpreter, s *ScopeContext) ([]byte, error) {
		if *pc != target {
			return first(pc, in, s)
		}
		if memory != s.Memory || !seen {
			f.Fatal("different frame")
		}
		arrived = true
		return nil, errStopToken
	}
	local[op] = &execute
	f.in.table = &local
	defer func() { f.in.table = base }()
	_, err := f.in.Run(c, nil, false)
	if !seen || arrived != (err == nil) {
		f.Fatalf("%s did not reach expected charge point: %v", op, err)
	}
	status := ".enter"
	switch err {
	case nil:
		f.entered++
	case ErrGasUintOverflow:
		status = ".overflow"
		f.overflow++
	case ErrOutOfGas:
		status = ".outOfGas"
		f.empty++
	default:
		f.Fatalf("%s: %v", op, err)
	}
	if !arrived && uint64(memory.Len()) != initial {
		f.Fatal("changed memory length after a failed charge")
	}
	if !arrived && memory.lastGasCost != cache {
		f.changedCache++
	}
	for i, x := range memory.store {
		var expected byte
		if uint64(i+1) == initial {
			expected = 0x5a
		}
		if x != expected {
			f.Fatalf("%s changed byte %d before handler", op, i)
		}
	}
	child := f.in.evm.CallGasTemp
	f.rows = append(f.rows, fmt.Sprintf("⟨%d,[%s],⟨%t,%t⟩,%d,⟨%d,%d⟩,⟨%s,%d,⟨%d,%d⟩,%d⟩⟩",
		op, strings.Join(args, ","), warm, empty, budget, initial, cache, status, c.Gas, memory.Len(), memory.lastGasCost, child))
	if !arrived {
		return 0
	}
	return budget - c.Gas - child
}

func (f *memBatch) profile() []string {
	var selected []string
	other := instructionSetForConfig(ghost.InternalNetGenesis().Config, false, big.NewInt(0), new(uint64))
	for i, entry := range f.in.table {
		if (entry.memorySize == nil) != (other[i].memorySize == nil) || entry.constantGas != other[i].constantGas {
			f.Fatalf("profile discrepancy at %d", i)
		}
		if entry.memorySize == nil {
			continue
		}
		if entry.dynamicGas == nil {
			f.Fatal("missing dynamic fee")
		}
		op := OpCode(i)
		selected = append(selected, fmt.Sprintf("⟨%d,%d⟩", i, entry.constantGas))
		a := memArgs(31, 7, 33, 20, 16, 63, 8)[:entry.minStack]
		switch op {
		case EXTCODECOPY:
			a[0].SetUint64(memTarget)
		case CALL, CALLCODE, DELEGATECALL, STATICCALL:
			a[1].SetUint64(memTarget)
		}
		// Independently observe the threshold, then compare both sides
		// with the Lean formula and exercise an existing allocation.
		exact := f.test(op, a, true, true, 0, 2000000)
		if exact == 0 || f.test(op, a, true, true, 0, exact) != exact ||
			f.test(op, a, true, true, 0, exact-1) != 0 {
			f.Fatalf("unexpected threshold for %s", op)
		}
		f.test(op, a, true, true, 96, 2000000)
	}
	return selected
}

func (f *memBatch) limits() {
	const maxSize = 0x1FFFFFFFE0
	for _, i := range []uint64{0, 30, 31, 32, 63, 64, 703, 704, maxSize - 1, maxSize, math.MaxUint64 - 33, math.MaxUint64 - 32, math.MaxUint64 - 1, math.MaxUint64} {
		// The huge requests have small budgets. No huge allocation occurs.
		f.test(MSTORE8, memArgs(i, 19), true, true, 32, 100000)
	}
	f.test(MLOAD, memArgs(0).large(0, 64), true, true, 0, 2)
	f.test(MLOAD, memArgs(0).large(0, 64), true, true, 0, 3)
	f.test(RETURN, memArgs(0, 0).large(0, 255), true, true, 32, 0)
	f.test(RETURN, memArgs(0, 0).large(1, 64), true, true, 0, 1)
	f.test(MCOPY, memArgs(0, 0, 0).large(1, 255), true, true, 32, 3)
	f.test(MCOPY, memArgs(0, 0, 1).large(1, 255), true, true, 32, 3)
	f.test(MCOPY, memArgs(3, 67, 39), true, true, 32, 40)
	f.test(MCOPY, memArgs(67, 3, 39), true, true, 32, 40)
	f.test(EXTCODECOPY, memArgs(memTarget, 0, 0, 33), false, false, 0, 2612)
	f.test(EXTCODECOPY, memArgs(memTarget, 0, 0, 33), false, false, 0, 2611)
	for _, size := range []uint64{49152, 49153} {
		f.test(CREATE, memArgs(0, 0, size), true, true, 0, 2000000)
		f.test(CREATE2, memArgs(0, 0, size, 1), true, true, 0, 2000000)
	}
	for _, gas := range []uint64{99, 100, 2599, 2600, 2605, 2606, 2670, 500000} {
		f.test(CALL, memArgs(0, memTarget, 0, 0, 32, 32, 32).large(0, 255), false, true, 0, gas)
	}
	for _, empty := range []bool{false, true} {
		f.test(CALL, memArgs(10000, memTarget, 1, 11, 96, 1, 0), false, empty, 32, 50000)
		f.test(CALLCODE, memArgs(9000, memTarget, 1, 0, 1, 0, 9), false, empty, 0, 50000)
	}
	for _, op := range []OpCode{DELEGATECALL, STATICCALL} {
		f.test(op, memArgs(10000, memTarget, 0, 64, 0, 33), false, false, 0, 30000)
		f.test(op, memArgs(50, memTarget, 0, 0, 0, 0).large(4, 255), true, true, 0, 500)
		f.test(op, memArgs(50, memTarget, 0, 0, 0, 1).large(4, 255), true, true, 0, 500)
	}
}

func (f *memBatch) costs() []string {
	var rows []string
	for _, seed := range []uint64{0, 32, 736} {
		for _, n := range []uint64{0, 1, 31, 32, 33, 704, 705, 736, 737, 0x1FFFFFFFDF, 0x1FFFFFFFE0, 0x1FFFFFFFE1, math.MaxUint64} {
			m := NewMemory()
			_, err := memoryGasCost(m, seed)
			if err != nil {
				f.Fatal(err)
			}
			m.Resize(seed)
			before := m.lastGasCost
			fee, err := memoryGasCost(m, n)
			outcome := fmt.Sprintf("some ⟨%d,%d⟩", fee, m.lastGasCost)
			if err != nil {
				if err != ErrGasUintOverflow || m.lastGasCost != before || fee != 0 {
					f.Fatal("unexpected gas error")
				}
				outcome = "none"
			}
			if uint64(m.Len()) != seed {
				f.Fatal("cost changed memory length")
			}
			rows = append(rows, fmt.Sprintf("⟨⟨%d,%d⟩,%d,%s⟩", seed, before, n, outcome))
		}
	}
	return rows
}

// Full unwrapped execution, including overlapping memory copy and
// return. The second MSTORE8 crosses the first quadratic price step.
func (f *memBatch) sequence() string {
	program := []byte{
		byte(PUSH1), 0x7a, byte(PUSH0), byte(MSTORE8),
		byte(PUSH1), 0x53, byte(PUSH2), 2, 192, byte(MSTORE8),
		byte(PUSH1), 2, byte(PUSH0), byte(PUSH1), 1, byte(MCOPY),
		byte(PUSH2), 2, 224, byte(PUSH0), byte(RETURN),
	}
	var used uint64
	var returned []byte
	for _, budget := range []uint64{1000, 106, 105} {
		c := NewContract(AccountRef(f.sender), AccountRef(f.self), new(uint256.Int), budget)
		c.SetCallCode(&f.self, common.Hash{}, program)
		data, err := f.in.Run(c, nil, false)
		if budget == 105 {
			if err != ErrOutOfGas {
				f.Fatalf("short sequence: %v", err)
			}
			continue
		}
		expected := make([]byte, 736)
		expected[0], expected[1], expected[704] = 0x7a, 0x7a, 0x53
		if err != nil || !bytes.Equal(data, expected) {
			f.Fatalf("sequence: %v, %d bytes", err, len(data))
		}
		if used != 0 && budget-c.Gas != used {
			f.Fatal("changed sequence cost")
		}
		used = budget - c.Gas
		returned = data
	}
	return fmt.Sprintf("def sequenceGas : Nat := %d\n\ndef program : List UInt8 := %s\n\ndef returned : List UInt8 := %s\n",
		used, vmStackList(program), vmStackList(returned))
}

func TestVMMemoryProjection(t *testing.T) {
	f := &memBatch{vmStackFixture: newVMStackFixture(t)}
	all := f.profile()
	f.limits()
	sample := f.costs()
	trace := f.sequence()
	t.Logf("%d memory rows, %d frame charges (%d entered, %d out of gas, %d size overflow), %d cache updates on failed frames, %d cost samples",
		len(all), len(f.rows), f.entered, f.empty, f.overflow, f.changedCache, len(sample))
	if err := f.state.Error(); err != nil {
		t.Fatal(err)
	}
	out := "-- Generated by the compiled Ghost interpreter.\nimport MemTypes\n\nnamespace Ghost.VMMemory\n\n" +
		"def observedOps : List (Nat × Nat) := [\n  " + strings.Join(all, ",\n  ") + "\n]\n\n" +
		"def frames : List Example := [\n  " + strings.Join(f.rows, ",\n  ") + "\n]\n\n" +
		"def quotes : List CostCase := [\n  " + strings.Join(sample, ",\n  ") + "\n]\n\n" +
		trace + "\nend Ghost.VMMemory\n"
	if err := os.WriteFile(os.Getenv("GHOST_VM_MEMORY"), []byte(out), 0600); err != nil {
		t.Fatal(err)
	}
}
