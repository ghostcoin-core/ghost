// Installed only as a local core/vm test overlay.
package vm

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
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/params/vars"
	"github.com/holiman/uint256"
)

func vmStackList[T any](items []T) string {
	return strings.ReplaceAll(fmt.Sprint(items), " ", ",")
}

type vmStackFixture struct {
	*testing.T
	in     *EVMInterpreter
	state  *state.StateDB
	self   common.Address
	sender common.Address
}

func newVMStackFixture(t *testing.T) *vmStackFixture {
	db, err := state.New(types.EmptyRootHash, state.NewDatabase(rawdb.NewMemoryDatabase()), nil)
	if err != nil {
		t.Fatal(err)
	}
	self, sender := common.Address{0x13}, common.Address{0x17}
	db.CreateAccount(self)
	db.CreateAccount(sender)
	db.Prepare(true, true, sender, common.Address{}, &self, nil, nil)
	ctx := BlockContext{
		CanTransfer: func(db StateDB, from common.Address, amount *uint256.Int) bool {
			return db.GetBalance(from).Cmp(amount) >= 0
		},
		Transfer: func(db StateDB, from, to common.Address, amount *uint256.Int) {
			db.SubBalance(from, amount)
			db.AddBalance(to, amount)
		},
		GetHash:     func(uint64) common.Hash { return common.Hash{} },
		BlockNumber: big.NewInt(1), Time: ghost.TestNetTimestamp + 1,
		GasLimit: 30000000, BaseFee: big.NewInt(1), Difficulty: big.NewInt(1),
	}
	env := NewEVM(ctx, TxContext{GasPrice: big.NewInt(1)}, db, ghost.TestNetGenesis().Config, Config{})
	return &vmStackFixture{t, env.interpreter.(*EVMInterpreter), db, self, sender}
}

func (f *vmStackFixture) frame(op OpCode, depth int) *Contract {
	c := NewContract(AccountRef(f.sender), AccountRef(f.self), new(uint256.Int), 1000000)
	// Destination zero allows JUMP to run with a zero operand.
	code := append([]byte{byte(JUMPDEST)}, bytes.Repeat([]byte{byte(PUSH0)}, depth)...)
	c.SetCallCode(&f.self, common.Hash{}, append(code, byte(op)))
	return c
}

func (f *vmStackFixture) refused(op OpCode, depth int, frozen, ctor bool, reason string) {
	f.Helper()
	c := f.frame(op, depth)
	c.frozen, c.constructing = frozen, ctor
	// Leave no gas after the prefix. These conditions precede gas charging.
	c.Gas = f.in.table[JUMPDEST].constantGas + uint64(depth)*f.in.table[PUSH0].constantGas
	_, err := f.in.Run(c, nil, false)
	switch e := err.(type) {
	case *ErrStackUnderflow:
		if reason == "under" && e.stackLen == depth && e.required == f.in.table[op].minStack {
			return
		}
	case *ErrStackOverflow:
		if reason == "over" && e.stackLen == depth && e.limit == f.in.table[op].maxStack {
			return
		}
	case *ErrFrozenOpcode:
		if reason == "frozen" && e.Opcode() == op {
			return
		}
	}
	f.Fatalf("%s depth %d: expected %s, got %v", op, depth, reason, err)
}

// Observe the original handler on an actual interpreter frame, then stop
// this test frame before another instruction could consume the result.
func (f *vmStackFixture) execute(op OpCode, depth int) (int, string, uint64) {
	f.Helper()
	snap := f.state.Snapshot()
	defer f.state.RevertToSnapshot(snap)
	c := f.frame(op, depth)
	base := f.in.table
	local := *base
	item := *local[op]
	original := item.execute
	after, status := -1, ""
	var next uint64
	item.execute = func(pc *uint64, in *EVMInterpreter, scope *ScopeContext) ([]byte, error) {
		if scope.Contract != c || *pc != uint64(depth+1) {
			return original(pc, in, scope)
		}
		if scope.Stack.len() != depth {
			f.Fatal("incorrect operand prefix")
		}
		_, err := original(pc, in, scope)
		after = scope.Stack.len()
		if op == PC && (after != depth+1 || !scope.Stack.peek().Eq(uint256.NewInt(uint64(depth+1)))) {
			f.Fatal("PC did not push its own index")
		}
		switch e := err.(type) {
		case nil:
			status, next = ".next", *pc+1
		case *ErrInvalidOpCode:
			if e.opcode != op {
				f.Fatal("invalid opcode changed")
			}
			status = ".invalid"
		default:
			switch err {
			case errStopToken:
				status = ".halt"
			case ErrExecutionReverted:
				status = ".revert"
			default:
				f.Fatalf("%s: %v", op, err)
			}
		}
		return nil, errStopToken
	}
	local[op] = &item
	f.in.table = &local
	defer func() { f.in.table = base }()
	if _, err := f.in.Run(c, nil, false); err != nil || after < 0 {
		f.Fatalf("handler %s depth %d did not complete: %v", op, depth, err)
	}
	return after, status, next
}

func (f *vmStackFixture) table() []string {
	other := instructionSetForConfig(ghost.InternalNetGenesis().Config, false, big.NewInt(0), new(uint64))
	var rows []string
	var under, over, denied, external int
	for n, entry := range f.in.table {
		op := OpCode(n)
		lo, hi := entry.minStack, entry.maxStack
		if other[n].minStack != lo || other[n].maxStack != hi {
			f.Fatalf("different profile at %d", op)
		}
		if lo > 0 {
			f.refused(op, lo-1, false, false, "under")
			under++
		}
		if hi < int(vars.StackLimit) {
			f.refused(op, hi+1, false, false, "over")
			over++
		}
		if frozenOpcodes[n] || constructorOpcodes[n] {
			f.refused(op, 0, true, constructorOpcodes[n], "frozen")
			denied++
		}
		if frozenExtcodeOpcodes[n] {
			f.refused(op, lo-1, true, false, "under")
			f.refused(op, lo, true, false, "frozen")
			external++
		}
		left, status, next := f.execute(op, lo)
		right, end, _ := f.execute(op, min(hi, int(vars.StackLimit)))
		if status != end {
			f.Fatalf("different exits at %d", op)
		}
		rows = append(rows, fmt.Sprintf("⟨%d,%d,%d,%t,%t,%t,%d,%d,%s,%d⟩",
			n, lo, hi, frozenOpcodes[n], constructorOpcodes[n], frozenExtcodeOpcodes[n], left, right, status, next))
	}
	f.Logf("256 slots at both boundaries, %d underflow, %d overflow, %d early refusals, %d address checks in both orders", under, over, denied, external)
	return rows
}

func (f *vmStackFixture) rearrangements() []string {
	var rows []string
	for op := OpCode(DUP1); op <= SWAP16; op++ {
		s := newstack()
		for n := 1; n <= 17; n++ {
			s.push(uint256.NewInt(uint64(n)))
		}
		pc := uint64(0)
		if _, err := f.in.table[op].execute(&pc, f.in, &ScopeContext{Stack: s}); err != nil || pc != 0 {
			f.Fatalf("unexpected shuffle %s: %v", op, err)
		}
		var values []uint64
		for i := range s.data {
			values = append(values, s.data[i].Uint64())
		}
		rows = append(rows, fmt.Sprintf("⟨%d,%s⟩", op, vmStackList(values)))
		returnStack(s)
	}
	return rows
}

func (f *vmStackFixture) immediates() []string {
	var rows []string
	for op := PUSH0; op <= PUSH32; op++ {
		n := int(op - PUSH0)
		for _, size := range []int{0, n / 2, n, n + 2} {
			s, c := newstack(), f.frame(op, 0)
			payload := make([]byte, size)
			for j := range payload {
				payload[j] = byte(j + 1)
			}
			c.Code = append(c.Code, payload...)
			pc := uint64(1)
			if _, err := f.in.table[op].execute(&pc, f.in, &ScopeContext{Stack: s, Contract: c}); err != nil || s.len() != 1 {
				f.Fatalf("unexpected immediate %s: %v", op, err)
			}
			rows = append(rows, fmt.Sprintf("⟨%d,%d,%s,%d⟩", op, size, s.peek().ToBig(), pc+1))
			returnStack(s)
		}
	}
	return rows
}

func (f *vmStackFixture) scan() {
	var count int
	for skip := 0; skip < 8; skip++ {
		for size := 0; size <= 32; size++ {
			head := append(bytes.Repeat([]byte{byte(JUMPDEST)}, skip), byte(PUSH0)+byte(size))
			code := append(head, bytes.Repeat([]byte{byte(JUMPDEST)}, size+1)...)
			for cut := 0; cut <= size+1; cut++ {
				snippet := code[:len(head)+cut]
				c := NewContract(AccountRef(f.sender), AccountRef(f.self), new(uint256.Int), 1000000)
				c.SetCallCode(&f.self, common.Hash{}, snippet)
				bits := codeBitmap(snippet)
				for i := range snippet {
					inside := i <= skip || i > skip+size
					if bits.codeSegment(uint64(i)) != inside ||
						c.validJumpdest(uint256.NewInt(uint64(i))) != (inside && i != skip) {
						f.Fatalf("wrong instruction boundary at %d, PUSH%d, alignment %d, cut %d", i, size, skip, cut)
					}
				}
				if c.GetOp(uint64(len(snippet))) != STOP || c.validJumpdest(uint256.NewInt(uint64(len(snippet)))) {
					f.Fatal("past the end of code")
				}
				count++
			}
		}
	}
	f.Logf("matched %d decoded prefixes across all PUSH sizes and eight alignments", count)
}

// Exercise repeated setters, including merges with earlier bits in the
// same byte and a final truncated payload extending into the padding.
func (f *vmStackFixture) packed() []string {
	var count int
	var samples []string
	for skip := 0; skip < 8; skip++ {
		for left := 0; left <= 32; left++ {
			for right := 0; right <= 32; right++ {
				code := append(bytes.Repeat([]byte{byte(JUMPDEST)}, skip), byte(PUSH0)+byte(left))
				code = append(code, bytes.Repeat([]byte{byte(PUSH32)}, left)...)
				code = append(code, byte(PUSH0)+byte(right))
				actual := codeBitmap(code)
				want := make([]byte, len(code)/8+1+4)
				for i := skip + 1; i < len(code)+right; i++ {
					if i != len(code)-1 {
						want[i/8] |= 1 << (i % 8)
					}
				}
				if !bytes.Equal(actual, want) {
					f.Fatalf("unexpected bitmap at alignment %d, PUSH%d then PUSH%d", skip, left, right)
				}
				count++
				if (left == 1 && right == 3) || (left == 7 && right == 32) {
					samples = append(samples, fmt.Sprintf("⟨%s,%s⟩", vmStackList(code), vmStackList([]byte(actual))))
				}
			}
		}
	}
	f.Logf("checked %d full bitmaps with two adjacent PUSH instructions", count)
	return samples
}

// Run complete short programs without wrapping any table entry.
func (f *vmStackFixture) jumps() []string {
	tests := []struct {
		code  []byte
		pc    int
		words string
		ok    bool
	}{
		{[]byte{0x60, 3, 0x56, 0x5b}, 2, "[3]", true},
		{[]byte{0x60, 4, 0x56, 0x60, 0x5b}, 2, "[4]", false},
		{[]byte{0x5f, 0x60, 5, 0x57, 0x60, 0x5b}, 3, "[0,5]", true},
		{[]byte{0x60, 1, 0x60, 6, 0x57, 0x60, 0x5b}, 4, "[1,6]", false},
		{[]byte{0x60, 1, 0x60, 5, 0x57, 0x5b}, 4, "[1,5]", true},
		{[]byte{0x60, 3, 0x56}, 2, "[3]", false},
		{[]byte{0x68, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0x56}, 10, "[18446744073709551616]", false},
	}
	var rows []string
	for _, trial := range tests {
		c := NewContract(AccountRef(f.sender), AccountRef(f.self), new(uint256.Int), 1000000)
		c.SetCallCode(&f.self, common.Hash{}, trial.code)
		_, err := f.in.Run(c, nil, false)
		if (err != nil && err != ErrInvalidJump) || (err == nil) != trial.ok {
			f.Fatalf("unexpected jump result at %d: %v", trial.pc, err)
		}
		rows = append(rows, fmt.Sprintf("⟨%s,%d,%s,%t⟩", vmStackList(trial.code), trial.pc, trial.words, err == nil))
	}
	return rows
}

func TestVMStackProjection(t *testing.T) {
	f := newVMStackFixture(t)
	rows := f.table()
	rearranged := f.rearrangements()
	immediates := f.immediates()
	f.scan()
	sample := f.packed()
	jumps := f.jumps()
	if err := f.state.Error(); err != nil {
		t.Fatal(err)
	}
	out := "-- Generated from the compiled Ghost interpreter tables and handlers.\nimport VMValues\n\nnamespace Ghost.VMStack\n\n" +
		"def observed : List Probe := [\n  " + strings.Join(rows, ",\n  ") + "\n]\n\n" +
		"def shuffled : List Shuffle := [\n  " + strings.Join(rearranged, ",\n  ") + "\n]\n\n" +
		"def pushed : List Immediate := [\n  " + strings.Join(immediates, ",\n  ") + "\n]\n\n" +
		"def bitmaps : List Bitmap := [\n  " + strings.Join(sample, ",\n  ") + "\n]\n\n" +
		"def jumps : List Jump := [\n  " + strings.Join(jumps, ",\n  ") + "\n]\n\nend Ghost.VMStack\n"
	if err := os.WriteFile(os.Getenv("GHOST_VM_STACK"), []byte(out), 0600); err != nil {
		t.Fatal(err)
	}
}
