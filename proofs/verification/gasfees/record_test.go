// This test is compiled as an overlay in the selected node's core package.
package core

import (
	"errors"
	"fmt"
	"math"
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

// Keep the actual gas remaining and counter at the last GetRefund in
// refundGas. Neither is reconstructed from the reported gas usage.
type chargeTrace struct {
	*state.StateDB
	st            *StateTransition
	prepaid       *big.Int
	seen          bool
	left, counter uint64
	credits       []common.Address
	amounts       []*big.Int
}

func (s *chargeTrace) SubBalance(addr common.Address, value *uint256.Int) {
	if s.prepaid == nil {
		if addr != s.st.msg.From {
			panic("unexpected gas payer")
		}
		s.prepaid = value.ToBig()
	}
	s.StateDB.SubBalance(addr, value)
}

func (s *chargeTrace) GetRefund() uint64 {
	s.seen = true
	s.left = s.st.gasRemaining
	s.counter = s.StateDB.GetRefund()
	s.credits, s.amounts = nil, nil
	return s.counter
}

func (s *chargeTrace) AddBalance(addr common.Address, value *uint256.Int) {
	if s.seen {
		s.credits = append(s.credits, addr)
		s.amounts = append(s.amounts, value.ToBig())
	}
	s.StateDB.AddBalance(addr, value)
}

type feeCase struct {
	name                  string
	cap, tip, base, value *big.Int
	funds                 *big.Int
	limit, pool           uint64
	to, beneficiary       int
	slots                 int
	expected              string
}

func gasTxCase(name string) feeCase {
	return feeCase{name: name, cap: big.NewInt(20), tip: big.NewInt(4), base: big.NewInt(7),
		value: big.NewInt(101), funds: big.NewInt(4_000_101), limit: 200_000,
		pool: 800_000, to: 1, beneficiary: 2, expected: ".success"}
}

func feeCases() []feeCase {
	var tests []feeCase
	add := func(name string, edit func(*feeCase)) {
		x := gasTxCase(name)
		edit(&x)
		tests = append(tests, x)
	}
	tests = append(tests, gasTxCase("exact maximum exposure"))
	add("exact intrinsic and pool", func(x *feeCase) { x.limit, x.pool = 83_744, 83_744 })
	add("priority limited by cap", func(x *feeCase) { x.cap = big.NewInt(8) })
	add("fee cap equals base", func(x *feeCase) { x.cap = big.NewInt(7) })
	add("zero tip", func(x *feeCase) { x.tip = new(big.Int) })
	add("sender is beneficiary", func(x *feeCase) { x.beneficiary = 0 })
	add("value sent to sender", func(x *feeCase) { x.to = 0 })
	add("receiver is beneficiary", func(x *feeCase) { x.beneficiary = 1 })
	add("all three coincide", func(x *feeCase) { x.to, x.beneficiary = 0, 0 })
	add("storage refund", func(x *feeCase) { x.slots = 1 })
	add("capped storage refund", func(x *feeCase) { x.slots = 8 })
	add("capped refund to beneficiary sender", func(x *feeCase) { x.slots, x.beneficiary = 8, 0 })
	add("revert after clearing storage", func(x *feeCase) { x.slots, x.expected = 2, ".reverted" })
	add("reverting beneficiary sender", func(x *feeCase) { x.expected, x.beneficiary = ".reverted", 0 })
	add("out of gas", func(x *feeCase) { x.slots, x.limit, x.expected = 2, 84_000, ".exceptional" })
	add("exceptional beneficiary sender", func(x *feeCase) { x.slots, x.limit, x.beneficiary, x.expected = 2, 84_000, 0, ".exceptional" })
	add("too little intrinsic gas", func(x *feeCase) { x.limit = 21_000 })
	add("cap below base", func(x *feeCase) { x.cap = big.NewInt(6) })
	add("priority above cap", func(x *feeCase) { x.tip = big.NewInt(21) })
	add("one unit short including value", func(x *feeCase) { x.funds.Sub(x.funds, common.Big1) })
	add("block pool one gas short", func(x *feeCase) { x.pool = x.limit - 1 })
	add("exposure over one word", func(x *feeCase) { x.cap = new(big.Int).Lsh(common.Big1, 240) })
	add("intermediate above one word", func(x *feeCase) {
		x.base = new(big.Int).Sub(new(big.Int).Lsh(common.Big1, 256), common.Big1)
		x.cap = new(big.Int).Set(x.base)
	})
	add("full gas pool word", func(x *feeCase) {
		x.limit, x.pool = math.MaxUint64, math.MaxUint64
		x.funds = new(big.Int).Lsh(common.Big1, 80)
	})
	add("wide funded price", func(x *feeCase) {
		x.base = new(big.Int).Lsh(common.Big1, 232)
		x.tip = new(big.Int).Lsh(common.Big1, 231)
		x.cap = new(big.Int).Add(x.base, x.tip)
		x.funds = new(big.Int).Add(new(big.Int).Mul(x.cap, new(big.Int).SetUint64(x.limit)), x.value)
	})
	return tests
}

func chargeStatus(t *testing.T, err error) string {
	t.Helper()
	switch {
	case err == nil, errors.Is(err, ErrIntrinsicGas):
		return ".ok"
	case errors.Is(err, ErrTipAboveFeeCap):
		return ".tipAbove"
	case errors.Is(err, ErrFeeCapTooLow):
		return ".belowBase"
	case errors.Is(err, ErrGasLimitReached):
		return ".blockGas"
	case errors.Is(err, ErrInsufficientFunds):
		if strings.Contains(err.Error(), "exceeds 256 bits") {
			return ".overflow"
		}
		return ".funds"
	default:
		t.Fatal(err)
		return ""
	}
}

func projectCharge(t *testing.T, x feeCase) string {
	t.Helper()
	genesis := ghost.TestNetGenesis()
	config := genesis.Config
	if err := ghost.CheckProfile(config); err != nil {
		t.Fatal(err)
	}
	block := big.NewInt(1)
	if !config.IsEnabled(config.GetEIP1559Transition, block) || !config.IsEnabled(config.GetEIP3529Transition, block) {
		t.Fatal("fee profile changed")
	}
	// Use an isolated genesis label and the existing deterministic test key.
	signer := types.NewGhostAccountSigner(types.LatestSigner(config), common.Hash{0xfa, 0x38})
	key := ghostBlockKey(42)
	addresses := [3]common.Address{{}, common.HexToAddress("0x11112222"), common.HexToAddress("0x33334444")}
	sign := func(to common.Address) *types.Transaction {
		tx, err := types.SignGhostAccountTx(signer, key, &types.GhostAccountTx{
			ChainID: config.GetChainID(), GasTipCap: x.tip, GasFeeCap: x.cap, Gas: x.limit,
			To: &to, Value: x.value,
		})
		if err != nil {
			t.Fatal(err)
		}
		return tx
	}
	tx := sign(addresses[1])
	sender, err := types.Sender(signer, tx)
	if err != nil {
		t.Fatal(err)
	}
	addresses[0] = sender
	if x.to == 0 {
		tx = sign(sender)
	}
	msg, err := TransactionToMessage(tx, signer, x.base)
	if err != nil {
		t.Fatal(err)
	}
	if msg.From != addresses[0] || msg.BlobHashes != nil || msg.SkipAccountChecks {
		t.Fatal("not an ordinary account message")
	}
	intrinsic, err := msg.intrinsicGas(false, true, true, true)
	if err != nil {
		t.Fatal(err)
	}
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	backend := state.NewDatabase(db)
	st, err := state.New(types.EmptyRootHash, backend, nil)
	if err != nil {
		t.Fatal(err)
	}
	st.SetBalance(addresses[0], uint256.MustFromBig(x.funds))
	st.SetBalance(addresses[1], uint256.NewInt(19))
	st.SetBalance(addresses[2], uint256.NewInt(29))
	var code []byte
	for i := 1; i <= x.slots; i++ {
		st.SetState(addresses[1], common.Hash{31: byte(i)}, common.Hash{31: 1})
		code = append(code, byte(vm.PUSH1), 0, byte(vm.PUSH1), byte(i), byte(vm.SSTORE))
	}
	if x.expected == ".reverted" {
		code = append(code, byte(vm.PUSH1), 0, byte(vm.PUSH1), 0, byte(vm.REVERT))
	}
	if len(code) != 0 {
		st.SetCode(addresses[1], code)
	}
	root, err := st.Commit(0, true)
	if err != nil {
		t.Fatal(err)
	}
	fresh := func() *state.StateDB {
		s, err := state.New(root, backend, nil)
		if err != nil {
			t.Fatal(err)
		}
		s.SetTxContext(tx.Hash(), 0)
		return s
	}
	before := uint64(17_000)
	if x.pool == math.MaxUint64 {
		before = 0
	}
	header := &types.Header{Number: block, Difficulty: common.Big1, BaseFee: x.base,
		GasLimit: x.pool + before, Time: genesis.Timestamp + 30}
	context := NewEVMBlockContext(header, nil, &addresses[x.beneficiary])
	tracer := &chargeTrace{StateDB: fresh()}
	evm := vm.NewEVM(context, NewEVMTxContext(msg), tracer, config, vm.Config{})
	gas := new(GasPool).AddGas(x.pool)
	tracer.st = NewStateTransition(evm, msg, gas)
	result, err := tracer.st.TransitionDb()
	status := chargeStatus(t, err)
	var used, refunded uint64
	halt := ".success"
	back, tip := new(big.Int), new(big.Int)
	if result != nil {
		if err != nil || !tracer.seen || len(tracer.amounts) != 2 || tracer.credits[0] != msg.From ||
			tracer.credits[1] != addresses[x.beneficiary] {
			t.Fatal("unexpected settlement sequence")
		}
		used, refunded = result.UsedGas, result.RefundedGas
		back, tip = tracer.amounts[0], tracer.amounts[1]
		switch result.Err {
		case nil:
		case vm.ErrExecutionReverted:
			halt = ".reverted"
		case vm.ErrOutOfGas:
			halt = ".exceptional"
		default:
			t.Fatal(result.Err)
		}
		if x.expected != halt {
			t.Fatalf("unexpected CALL outcome %s", halt)
		}
		if halt == ".success" && x.slots > 0 && (refunded == 0 || (x.slots == 8) != (refunded < tracer.counter)) {
			t.Fatal("wrong refund regime")
		}
		if result.Failed() && tracer.counter != 0 {
			t.Fatal("refund survived failed CALL")
		}
	} else if err == nil || tracer.seen {
		t.Fatal("unexpected settlement after rejection")
	}
	if tracer.prepaid == nil {
		tracer.prepaid = new(big.Int)
	}

	// Compare an independent run through the processor's unwrapped StateDB.
	direct := fresh()
	gp := new(GasPool).AddGas(x.pool)
	cumulative := before
	receipt, directErr := applyTransaction(msg, config, gp, direct, block, common.Hash{}, tx, &cumulative,
		vm.NewEVM(context, vm.TxContext{}, direct, config, vm.Config{}))
	if fmt.Sprint(err) != fmt.Sprint(directErr) || (result == nil) != (receipt == nil) ||
		gp.Gas() != gas.Gas() || cumulative != before+used || tracer.GetNonce(msg.From) != direct.GetNonce(msg.From) {
		t.Fatal("receipt run differs from observed transition")
	}
	if receipt != nil && (receipt.GasUsed != used || receipt.CumulativeGasUsed != cumulative ||
		(receipt.Status == types.ReceiptStatusFailed) != result.Failed()) {
		t.Fatal("receipt mismatch")
	}
	for _, addr := range addresses {
		if !tracer.GetBalance(addr).Eq(direct.GetBalance(addr)) {
			t.Fatal("different balance in receipt run")
		}
	}
	for i := 1; i <= x.slots; i++ {
		slot := common.Hash{31: byte(i)}
		want := common.Hash{}
		if result == nil || result.Failed() {
			want = common.Hash{31: 1}
		}
		if tracer.GetState(addresses[1], slot) != want || direct.GetState(addresses[1], slot) != want {
			t.Fatal("CALL storage mismatch")
		}
	}
	return fmt.Sprintf("  -- %s\n  (⟨⟨%d,%s,%s,%s,%s⟩,%s,%d,%d,%d,%d,%s,⟨%d,%d⟩⟩,\n   ⟨%s,%t,%s,%s,%s,%s,%s,%d,%d,%d,%d,⟨%s,%s,%s⟩,%d⟩)",
		x.name, x.limit, x.cap, x.tip, x.base, x.value, x.funds, x.pool, intrinsic, x.to, x.beneficiary,
		x.expected, tracer.left, tracer.counter,
		status, receipt != nil, halt, msg.GasPrice, tracer.prepaid, back, tip, used, refunded,
		tracer.st.gasRemaining, gas.Gas(), direct.GetBalance(addresses[0]), direct.GetBalance(addresses[1]),
		direct.GetBalance(addresses[2]), direct.GetNonce(msg.From))
}

func TestGasAccountingProjection(t *testing.T) {
	var rows []string
	for _, x := range feeCases() {
		t.Run(x.name, func(t *testing.T) { rows = append(rows, projectCharge(t, x)) })
	}
	data := "-- Generated by the compiled ordinary account transition.\nimport GasTrials\n\nnamespace Ghost.GasFees\n\ndef observed : List (Trial × Report) := [\n" +
		strings.Join(rows, ",\n") + "\n]\n\nend Ghost.GasFees\n"
	if err := os.WriteFile(os.Getenv("GHOST_GAS_OBSERVED"), []byte(data), 0600); err != nil {
		t.Fatal(err)
	}
}

// The signed message decoder already bounds these fields. Check the two
// corresponding StateTransition guards separately on constructed messages.
func TestAccountFeeWidthChecks(t *testing.T) {
	config := ghost.TestNetGenesis().Config
	from := common.HexToAddress("0x12340000")
	to := common.HexToAddress("0x23450000")
	wide := new(big.Int).Lsh(common.Big1, 256)
	for _, tc := range []struct {
		fee, tip *big.Int
		want     error
	}{
		{wide, common.Big1, ErrFeeCapVeryHigh},
		{common.Big1, wide, ErrTipVeryHigh},
	} {
		db := rawdb.NewMemoryDatabase()
		defer db.Close()
		st, err := state.New(types.EmptyRootHash, state.NewDatabase(db), nil)
		if err != nil {
			t.Fatal(err)
		}
		st.SetBalance(from, uint256.NewInt(500_000))
		msg := &Message{From: from, To: &to, GasLimit: 100_000, GasPrice: common.Big1, GasFeeCap: tc.fee,
			GasTipCap: tc.tip, Value: new(big.Int)}
		gp := new(GasPool).AddGas(300_000)
		ctx := vm.BlockContext{BlockNumber: common.Big1, BaseFee: common.Big1}
		evm := vm.NewEVM(ctx, NewEVMTxContext(msg), st, config, vm.Config{})
		result, err := ApplyMessage(evm, msg, gp)
		if !errors.Is(err, tc.want) || result != nil || gp.Gas() != 300_000 || !st.GetBalance(from).Eq(uint256.NewInt(500_000)) {
			t.Fatalf("expected refusal before purchase, got %v", err)
		}
	}
}
