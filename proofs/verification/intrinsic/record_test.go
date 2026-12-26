// Compiled as an overlay in the node's core package.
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
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/holiman/uint256"
)

// Capture the exact working state before the first call, creation or
// commit. On rejection, report the state left at the error return.
type intrinsicState struct {
	*state.StateDB
	transition                   *StateTransition
	booked                       bool
	balance, pool, initial, left uint64
}

func (s *intrinsicState) capture() {
	st := s.transition
	s.initial, s.left, s.pool = st.initialGas, st.gasRemaining, st.gp.Gas()
	b := s.GetBalance(st.msg.From)
	if !b.IsUint64() {
		panic("unexpected fixture balance")
	}
	s.balance = b.Uint64()
}

func (s *intrinsicState) Prepare(a, b bool, sender, coinbase common.Address, dst *common.Address, precompiles []common.Address, access types.AccessList) {
	if !a || s.booked {
		panic("expected one active access-list preparation")
	}
	s.booked = true
	s.capture()
	s.StateDB.Prepare(a, b, sender, coinbase, dst, precompiles, access)
}

type intrinsicCase struct {
	name, route string
	data        []byte
	access      types.AccessList
	limit       uint64
	// A nonzero scheme exercises the converter used after root checks.
	binding uint16
	want    string
}

func intrinsicCases(t *testing.T) []intrinsicCase {
	tag := make([]byte, ghostpriv.LookupTagSize)
	tag[0] = 3
	body, err := ghostpriv.LookupCommitData(common.Hash{31: 1}, make([]byte, ghostpriv.SaltSize), make([]byte, ghostpriv.NoteSize), tag)
	if err != nil {
		t.Fatal(err)
	}
	repeated := types.AccessList{
		{Address: common.Address{0x45}, StorageKeys: []common.Hash{{1}, {1}}},
		{Address: common.Address{0x45}, StorageKeys: []common.Hash{{1}}},
		{Address: common.Address{0x46}},
	}
	mixed := []byte{0, 0, 1, 2, 0, 255}
	return []intrinsicCase{
		{"exact empty", ".call", nil, nil, 83744, 0, ".ready"},
		{"one short", ".call", nil, nil, 83743, 0, ".short"},
		{"empty access", ".call", []byte{}, types.AccessList{}, 90000, 0, ".ready"},
		{"zero byte", ".call", []byte{0}, nil, 83748, 0, ".ready"},
		{"nonzero byte", ".call", []byte{255}, nil, 83760, 0, ".ready"},
		{"mixed data and repetitions", ".call", mixed, repeated, 96704, 0, ".ready"},
		{"repetitions one short", ".call", mixed, repeated, 96703, 0, ".short"},
		{"empty creation", ".create", nil, nil, 115744, 0, ".ready"},
		{"one byte creation", ".create", []byte{0}, nil, 115750, 0, ".ready"},
		{"below word", ".create", make([]byte, 31), nil, 200000, 0, ".ready"},
		{"at word", ".create", make([]byte, 32), nil, 200000, 0, ".ready"},
		{"above word", ".create", make([]byte, 33), nil, 200000, 0, ".ready"},
		{"access creation", ".create", mixed, repeated, 200000, 0, ".ready"},
		{"largest initcode", ".create", make([]byte, 49152), nil, 500000, 0, ".ready"},
		{"oversize initcode", ".create", make([]byte, 49153), nil, 500000, 0, ".initSize"},
		{"short before size", ".create", make([]byte, 49153), nil, 100000, 0, ".short"},
		{"coin commit", ".coin", body, nil, 500000, 0, ".ready"},
		{"data commit", ".data", body, repeated, 500000, 0, ".ready"},
		{"short coin before purchase", ".coin", body, nil, 100000, 0, ".short"},
		{"short data before purchase", ".data", body, nil, 100000, 0, ".short"},
		{"binding exact", ".call", nil, nil, 42024, 1, ".ready"},
		{"binding short", ".call", nil, nil, 42023, 1, ".short"},
		{"binding access", ".call", mixed, repeated, 100000, 3, ".ready"},
		{"binding creation", ".create", make([]byte, 33), nil, 100000, 1, ".ready"},
		{"binding commit", ".data", body, nil, 500000, 3, ".ready"},
	}
}

func intrinsicBody(data []byte, access types.AccessList) string {
	var runs, keys []string
	for len(data) != 0 {
		end := 1
		for end < len(data) && data[end] == data[0] {
			end++
		}
		runs = append(runs, fmt.Sprintf("(%d,%d)", end, data[0]))
		data = data[end:]
	}
	for _, a := range access {
		keys = append(keys, fmt.Sprint(len(a.StorageKeys)))
	}
	return fmt.Sprintf("[%s],[%s]", strings.Join(runs, ","), strings.Join(keys, ","))
}

func intrinsicRow(t *testing.T, x intrinsicCase) string {
	genesis := ghost.TestNetGenesis()
	config := genesis.Config
	block := big.NewInt(1)
	when := genesis.Timestamp + 30
	if err := ghost.CheckProfile(config); err != nil {
		t.Fatal(err)
	}
	if !config.IsEnabled(config.GetEIP2Transition, block) || !config.IsEnabled(config.GetEIP2028Transition, block) ||
		!(config.IsEnabled(config.GetEIP3860Transition, block) || config.IsEnabledByTime(config.GetEIP3860TransitionTime, &when)) {
		t.Fatal("inactive intrinsic profile")
	}
	addr := common.HexToAddress("0x12345678")
	to := &addr
	value := new(big.Int)
	switch x.route {
	case ".call":
	case ".create":
		to = nil
	case ".coin":
		to, value = &ghost.CommitEntryAddress, big.NewInt(37)
	case ".data":
		to, value = &ghost.DataCommitEntryAddress, ghostpriv.DataReserve.ToBig()
	default:
		t.Fatal("unknown destination")
	}
	var tx *types.Transaction
	var msg *Message
	var err error
	base := big.NewInt(5)
	kind := ".account"
	if x.binding == 0 {
		signer := types.NewGhostAccountSigner(types.LatestSigner(config), common.Hash{0xed, 0x14})
		tx, err = types.SignGhostAccountTx(signer, ghostBlockKey(73), &types.GhostAccountTx{
			ChainID: config.GetChainID(), GasFeeCap: big.NewInt(12), GasTipCap: big.NewInt(2),
			Gas: x.limit, Value: value, To: to, Data: x.data, AccessList: x.access,
		})
		if err != nil {
			t.Fatal(err)
		}
		msg, err = TransactionToMessage(tx, signer, base)
	} else {
		kind = ".binding"
		binding := types.NewGhostBinding(common.Address{0x31}, common.Hash{0x29}, common.Hash{0x19})
		tx = types.NewTx(&types.GhostBindingTx{
			ChainID: config.GetChainID(), GasFeeCap: big.NewInt(12), GasTipCap: big.NewInt(2),
			Gas: x.limit, Value: value, To: to, Data: x.data, AccessList: x.access,
			Scheme: types.GhostScheme(x.binding), Binding: binding,
		})
		if err := tx.CheckGhostBindingShape(); err != nil {
			t.Fatal(err)
		}
		msg, err = ghostBindingMessage(tx, x.binding, binding, binding.KeyIdentity(), base)
	}
	if err != nil {
		t.Fatal(err)
	}
	encoded, err := tx.MarshalBinary()
	if err != nil {
		t.Fatal(err)
	}
	raw, err := IntrinsicGas(msg.Data, msg.AccessList, msg.To == nil, true, true, true)
	if err != nil {
		t.Fatal(err)
	}
	intrinsic, err := msg.intrinsicGas(msg.To == nil, true, true, true)
	if err != nil {
		t.Fatal(err)
	}

	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	stateDB, err := state.New(types.EmptyRootHash, state.NewDatabase(db), nil)
	if err != nil {
		t.Fatal(err)
	}
	traced := &intrinsicState{StateDB: stateDB}
	traced.SetBalance(msg.From, uint256.NewInt(1_000_000_000_000_000_000))
	traced.SetTxContext(tx.Hash(), 0)
	header := &types.Header{Number: block, Difficulty: common.Big1, BaseFee: base, GasLimit: 4_000_000, Time: when}
	evm := vm.NewEVM(NewEVMBlockContext(header, nil, &common.Address{0x44}), NewEVMTxContext(msg), traced, config, vm.Config{})
	gp := new(GasPool).AddGas(header.GasLimit)
	traced.transition = NewStateTransition(evm, msg, gp)
	result, err := traced.transition.TransitionDb()
	var used uint64
	status := ".ready"
	switch {
	case errors.Is(err, ErrIntrinsicGas):
		status = ".short"
	case errors.Is(err, ErrMaxInitCodeSizeExceeded):
		status = ".initSize"
	case err != nil:
		t.Fatal(err)
	}
	if status != x.want || traced.booked != (result != nil) || traced.booked != (err == nil) {
		t.Fatalf("unexpected execution status %s, prepared %t, err %v", status, traced.booked, err)
	}
	if traced.booked {
		if result.Failed() || result.RefundedGas != 0 {
			t.Fatalf("expected an empty execution or STOP, got %v", result.Err)
		}
		used = result.UsedGas
	} else {
		traced.capture()
	}
	return fmt.Sprintf("  -- %s\n  (⟨%s,%d,%s,%d,%s,%s,%d⟩,\n   ⟨%d,%d,%d,%s,%d,%d,%d,%d,%d⟩)",
		x.name, kind, msg.GhostAccountScheme, x.route, x.limit, value, intrinsicBody(x.data, x.access), len(encoded),
		raw, msg.ExtraIntrinsicGas, intrinsic, status, traced.balance, traced.pool, traced.initial, traced.left, used)
}

func TestIntrinsicProfileRows(t *testing.T) {
	var rows []string
	for _, x := range intrinsicCases(t) {
		t.Run(x.name, func(t *testing.T) { rows = append(rows, intrinsicRow(t, x)) })
	}
	path := os.Getenv("GHOST_INTRINSIC_ROWS")
	code := "-- Generated from the pinned Go node.\nimport IntrinsicTrial\n\nnamespace Ghost.Intrinsic\n\ndef observed : List (Trial × Report) := [\n" +
		strings.Join(rows, ",\n") + "\n]\n\n"
	code += intrinsicEdges(t)
	if err := os.WriteFile(path, []byte(code), 0600); err != nil {
		t.Fatal(err)
	}
}

// Direct calls use synthetic, shape-sized fields. Only their lengths enter
// the tariff. No key validation or signature claim follows from these rows.
func intrinsicEdges(t *testing.T) string {
	var sizes, schemes, extras []string
	for _, n := range []uint64{0, 1, 31, 32, 33, 64, 49152, 49153, math.MaxUint64 - 32, math.MaxUint64 - 31, math.MaxUint64 - 30, math.MaxUint64} {
		sizes = append(sizes, fmt.Sprintf("  (%d,%d)", n, toWordSize(n)))
	}
	for _, id := range []uint16{0, 1, 2, 3, 4, 5, 65535} {
		pk, sig, known := types.GhostSchemeSizes(id)
		tx := types.NewTx(&types.GhostAccountTx{
			Scheme: types.GhostScheme(id), PublicKey: make([]byte, pk), Signature: make([]byte, sig),
			ChainID: common.Big1, GasTipCap: common.Big1, GasFeeCap: common.Big1, Value: new(big.Int),
		})
		account, aerr := GhostAccountExtraIntrinsicGas(tx)
		binding, berr := GhostBindingExtraIntrinsicGas(id)
		if known {
			if aerr != nil || berr != nil {
				t.Fatalf("scheme %d: %v %v", id, aerr, berr)
			}
			schemes = append(schemes, fmt.Sprintf("  (%d, some %d, some %d)", id, account, binding))
		} else {
			if !errors.Is(aerr, ErrGhostAccountVerifyGas) || !errors.Is(berr, types.ErrGhostAccountScheme) || account != 0 || binding != 0 {
				t.Fatalf("scheme %d: %v %v", id, aerr, berr)
			}
			schemes = append(schemes, fmt.Sprintf("  (%d, none, none)", id))
		}
	}
	ordinary := common.Address{0x27}
	for _, tc := range []struct {
		route string
		addr  *common.Address
		room  uint64
	}{
		{".call", &ordinary, 21000}, {".coin", &ghost.CommitEntryAddress, 221000}, {".data", &ghost.DataCommitEntryAddress, 221000},
	} {
		for _, n := range []uint64{math.MaxUint64 - tc.room - 1, math.MaxUint64 - tc.room, math.MaxUint64 - tc.room + 1, math.MaxUint64} {
			msg := &Message{To: tc.addr, ExtraIntrinsicGas: n}
			amount, err := msg.intrinsicGas(false, true, true, true)
			got := "none"
			if err == nil {
				got = fmt.Sprintf("some %d", amount)
			} else if !errors.Is(err, ErrGasUintOverflow) || amount != 0 {
				t.Fatal(err)
			}
			extras = append(extras, fmt.Sprintf("  (%s,%d,%s)", tc.route, n, got))
		}
	}
	return "def observedSizes : List (Nat × Nat) := [\n" + strings.Join(sizes, ",\n") + "\n]\n\n" +
		"def observedSchemes : List (Nat × Option Nat × Option Nat) := [\n" + strings.Join(schemes, ",\n") + "\n]\n\n" +
		"def observedExtras : List (Destination × Nat × Option Nat) := [\n" + strings.Join(extras, ",\n") + "\n]\n\nend Ghost.Intrinsic\n"
}

func TestIntrinsicCostEdges(t *testing.T) {
	tx := types.NewTx(&types.GhostBindingTx{Scheme: types.GhostScheme(1), ChainID: common.Big1,
		GasTipCap: common.Big1, GasFeeCap: common.Big1, Value: new(big.Int)})
	if got, err := GhostAccountExtraIntrinsicGas(tx); got != 0 || err != nil {
		t.Fatalf("account charge on binding: %d %v", got, err)
	}
	// Compare activated and pre-activation branches with the same input.
	data := make([]byte, 33)
	data[0] = 1
	for _, tc := range []struct {
		homestead, istanbul, shanghai bool
		want                          uint64
	}{
		{false, false, false, 21000 + 68 + 32*4},
		{true, false, false, 53000 + 68 + 32*4},
		{true, true, false, 53000 + 16 + 32*4},
		{true, true, true, 53000 + 16 + 32*4 + 2*2},
	} {
		amount, err := IntrinsicGas(data, nil, true, tc.homestead, tc.istanbul, tc.shanghai)
		if err != nil || amount != tc.want {
			t.Fatalf("activation cost: got %d, want %d, err %v", amount, tc.want, err)
		}
	}
}
