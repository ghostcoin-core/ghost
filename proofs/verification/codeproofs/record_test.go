package ghostpriv

import (
	"bufio"
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"math/big"
	"os"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus/ghostrules"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/holiman/uint256"
)

// TestRecordCodeProofs executes the compiled production Go functions across
// boundary and nominal cases and emits deterministic observations for kernel
// differential verification against ExtractedGo.lean.
func TestRecordCodeProofs(t *testing.T) {
	outPath := os.Getenv("GHOST_CODEPROOFS_GO_OBS")
	if outPath == "" {
		t.Fatal("GHOST_CODEPROOFS_GO_OBS not set")
	}
	f, err := os.Create(outPath)
	if err != nil {
		t.Fatal(err)
	}
	w := bufio.NewWriter(f)

	// 1. BlockReward across Launch30s and Launch60s.
	profiles := []struct {
		name string
		p    ghostrules.Params
	}{
		{"launch30s", ghostrules.Launch30s()},
		{"launch60s", ghostrules.Launch60s()},
	}
	for _, pr := range profiles {
		span := ghostrules.EmissionHalfLife / pr.p.BlockTime
		heights := []uint64{
			0, 1, 2, 100,
			span - 1, span, span + 1,
			2*span + 1, 5*span + 1, 6*span + 1,
			255*span + 1, math.MaxUint64,
		}
		for _, h := range heights {
			rew := pr.p.BlockReward(h)
			fmt.Fprintf(w, "reward %s %d %s\n", pr.name, h, rew.Dec())
		}
	}

	// 2. CheckTimestamp across all 4 return classifications and boundaries.
	p30 := ghostrules.Launch30s()
	const maxTS uint64 = 1 << 63
	tsCases := [][3]uint64{
		{0, 0, 0},
		{0, 1, 0},
		{0, 30, 0},
		{0, 31, 0},
		{100, 100, 100},
		{100, 101, 70},
		{100, 101, 71},
		{100, 130, 100},
		{100, 131, 100},
		{maxTS - 2, maxTS - 1, math.MaxUint64},
		{maxTS - 1, maxTS, math.MaxUint64},
		{0, math.MaxUint64, math.MaxUint64},
	}
	for _, c := range tsCases {
		err := p30.CheckTimestamp(c[0], c[1], c[2])
		tag := "ok"
		switch {
		case err == nil:
			tag = "ok"
		case errors.Is(err, ghostrules.ErrTimestampOverflow):
			tag = "errOverflow"
		case errors.Is(err, ghostrules.ErrTimestampNotAfterParent):
			tag = "errNotAfterParent"
		case errors.Is(err, ghostrules.ErrTimestampTooFarAhead):
			tag = "errTooFarAhead"
		default:
			t.Fatalf("unexpected CheckTimestamp error: %v", err)
		}
		fmt.Fprintf(w, "timestamp %d %d %d %s\n", c[0], c[1], c[2], tag)
	}

	// 3. WindowStart.
	for _, h := range []uint64{0, 1, 2, 3, 4, 5, 7, 8, 999} {
		fmt.Fprintf(w, "window_start %d %d\n", h, WindowStart(h))
	}

	// 4. WindowFeeGas and CoverGas.
	wfCases := []struct {
		bRef int64
		gas  uint64
	}{
		{0, GasPriv},
		{1, GasPriv},
		{100, GasPriv},
		{1_000_000_000, GasPriv},
		{777_777_777, GasPrivV1},
		{-1, GasPriv},
	}
	for _, c := range wfCases {
		fee, err := WindowFeeGas(big.NewInt(c.bRef), c.gas)
		if err != nil {
			fmt.Fprintf(w, "window_fee %d %d err 0 0 0 0 0\n", c.bRef, c.gas)
		} else {
			fmt.Fprintf(w, "window_fee %d %d ok %s %s %s %s %s\n",
				c.bRef, c.gas, fee.Price.Dec(), fee.BasePart.Dec(), fee.Burn.Dec(), fee.Tip.Dec(), fee.Total.Dec())
		}
	}

	baseFee, err := WindowFeeGas(big.NewInt(1_000_000_000), GasPriv)
	if err != nil {
		t.Fatal(err)
	}
	coverBetas := []int64{
		-1,
		0,
		1_000_000_000,
		int64(baseFee.Price.Uint64()),
		int64(baseFee.Price.Uint64()) + 50_000_000,
		int64(baseFee.Price.Uint64()) * 2,
	}
	for _, beta := range coverBetas {
		out, err := baseFee.CoverGas(big.NewInt(beta), GasPriv)
		switch {
		case err == nil:
			fmt.Fprintf(w, "cover_gas %s %s %d %d ok %s %s\n",
				baseFee.Price.Dec(), baseFee.Total.Dec(), beta, GasPriv, out.Burn.Dec(), out.Tip.Dec())
		case errors.Is(err, ErrBaseFee):
			fmt.Fprintf(w, "cover_gas %s %s %d %d baseFee 0 0\n",
				baseFee.Price.Dec(), baseFee.Total.Dec(), beta, GasPriv)
		case errors.Is(err, ErrRevealCover):
			fmt.Fprintf(w, "cover_gas %s %s %d %d revealCover 0 0\n",
				baseFee.Price.Dec(), baseFee.Total.Dec(), beta, GasPriv)
		default:
			t.Fatalf("unexpected CoverGas error: %v", err)
		}
	}

	// 5. DecodeReveal envelope dispatch on real byte slices.
	decodeCases := []struct {
		txType  byte
		envLen  int
		version uint16
		tagZero bool
	}{
		{0x50, EnvelopeSize, RevealVersion, false},
		{0x50, EnvelopeSizeV1, RevealVersionV1, true},
		{0x51, EnvelopeSize, RevealVersion, false},
		{0x50, 128, RevealVersion, false},
		{0x50, EnvelopeSize, RevealVersionV1, false},
		{0x50, EnvelopeSizeV1, RevealVersion, true},
		{0x50, EnvelopeSize, RevealVersion, true},
	}
	for _, c := range decodeCases {
		env := make([]byte, c.envLen)
		if c.envLen > 0 {
			env[0] = c.txType
		}
		if c.envLen >= 3 {
			binary.BigEndian.PutUint16(env[1+offVersion:], c.version)
		}
		if c.envLen == EnvelopeSize && !c.tagZero {
			env[1+offRemainderTag] = 1
		}
		r, err := DecodeReveal(env)
		switch {
		case err == nil:
			fmt.Fprintf(w, "decode_reveal %d %d %d %t ok %d %d\n",
				c.txType, c.envLen, c.version, c.tagZero, r.Version, r.Gas())
		case errors.Is(err, ErrRevealLength):
			fmt.Fprintf(w, "decode_reveal %d %d %d %t length 0 0\n",
				c.txType, c.envLen, c.version, c.tagZero)
		case errors.Is(err, ErrRevealVersion):
			fmt.Fprintf(w, "decode_reveal %d %d %d %t version 0 0\n",
				c.txType, c.envLen, c.version, c.tagZero)
		case errors.Is(err, ErrRevealTag):
			fmt.Fprintf(w, "decode_reveal %d %d %d %t zeroTag 0 0\n",
				c.txType, c.envLen, c.version, c.tagZero)
		default:
			t.Fatalf("unexpected DecodeReveal error: %v", err)
		}
	}

	// 6. readAmount on valid and invalid 32-byte and wrong-length slices.
	amountCases := []struct {
		length int
		badIdx int
	}{
		{32, -1},
		{32, 0},
		{32, 19},
		{32, 20},
		{32, 31},
		{31, -1},
	}
	for _, c := range amountCases {
		buf := make([]byte, c.length)
		if c.badIdx >= 0 {
			buf[c.badIdx] = 7
		}
		_, err := readAmount(buf)
		fmt.Fprintf(w, "read_amount %d %d %t\n", c.length, c.badIdx, err == nil)
	}

	// 7. EscrowSlot transitions executed through production OpenEscrowSlot,
	// PayEscrowSlot, RecommitEscrowSlot, DebitEscrowSlot, and CloseEscrowSlot
	// against an in-memory production StateDB.
	st, err := state.New(types.EmptyRootHash, state.NewDatabase(rawdb.NewMemoryDatabase()), nil)
	if err != nil {
		t.Fatal(err)
	}
	policyAddr := common.HexToAddress("0x222222222222222222222222222222222222beef")
	destAddr := common.HexToAddress("0x111111111111111111111111111111111111cafe")
	var recommitSalt [SaltSize]byte
	recommitSalt[0] = 0x42
	var recommitNote [NoteSize]byte
	recommitNote[0] = 0x24
	recommitF := common.HexToHash("0x1111111111111111111111111111111111111111111111111111111111111111")

	slotsEqual := func(a, b *EscrowSlot) bool {
		return a.Open == b.Open &&
			a.ActionNonce == b.ActionNonce &&
			a.Remaining.Eq(b.Remaining) &&
			a.Out.Eq(b.Out) &&
			a.Paid.Eq(b.Paid) &&
			a.Recommitted.Eq(b.Recommitted) &&
			a.ActionDebits.Eq(b.ActionDebits) &&
			a.Forfeited.Eq(b.Forfeited)
	}
	recordEscrow := func(marker common.Hash, op string, arg uint64) {
		before, ok := ReadEscrowSlot(st, marker)
		if !ok {
			t.Fatalf("missing escrow slot for marker %x", marker)
		}
		escrowBefore := TotalEscrow(st)
		var opErr error
		switch op {
		case "pay":
			opErr = PayEscrowSlot(st, 10, policyAddr, marker, destAddr, uint256.NewInt(arg))
		case "recommit":
			opErr = RecommitEscrowSlot(st, 10, policyAddr, marker, recommitF, recommitSalt, uint256.NewInt(arg), recommitNote)
		case "debit":
			opErr = DebitEscrowSlot(st, 10, policyAddr, marker, uint256.NewInt(arg))
		case "close":
			opErr = CloseEscrowSlot(st, 10, policyAddr, marker)
		default:
			t.Fatalf("unknown escrow op %q", op)
		}
		status := "ok"
		switch {
		case opErr == nil:
			status = "ok"
		case errors.Is(opErr, ErrEscrowSlotClosed):
			status = "closed"
		case errors.Is(opErr, ErrEscrowAmount):
			status = "amount"
		case errors.Is(opErr, ErrEscrowNonce):
			status = "nonce"
		default:
			t.Fatalf("unexpected escrow error on %s(%d): %v", op, arg, opErr)
		}
		after, ok := ReadEscrowSlot(st, marker)
		if !ok {
			t.Fatalf("escrow slot disappeared after %s(%d)", op, arg)
		}
		if opErr != nil {
			if !slotsEqual(before, after) {
				t.Fatalf("rejected %s(%d) mutated slot: before=%+v after=%+v", op, arg, before, after)
			}
			if !TotalEscrow(st).Eq(escrowBefore) {
				t.Fatalf("rejected %s(%d) mutated total_escrow: before=%s after=%s", op, arg, escrowBefore.Dec(), TotalEscrow(st).Dec())
			}
		}
		fmt.Fprintf(w, "escrow %t %d %s %s %s %s %s %s %s %d %s %t %d %s %s %s %s %s %t\n",
			before.Open, before.ActionNonce, before.Remaining.Dec(), before.Out.Dec(),
			before.Paid.Dec(), before.Recommitted.Dec(), before.ActionDebits.Dec(), before.Forfeited.Dec(),
			op, arg, status,
			after.Open, after.ActionNonce, after.Remaining.Dec(), after.Paid.Dec(),
			after.Recommitted.Dec(), after.ActionDebits.Dec(), after.Forfeited.Dec(), after.Balanced())
	}

	marker1 := common.HexToHash("0x0000000000000000000000000000000000000000000000000000000000000001")
	if err := OpenEscrowSlot(st, marker1, &EscrowSlot{
		Policy: policyAddr,
		Out:    uint256.NewInt(1000),
		Height: 5,
	}); err != nil {
		t.Fatalf("OpenEscrowSlot(marker1): %v", err)
	}
	recordEscrow(marker1, "pay", 250)
	recordEscrow(marker1, "pay", 0)
	recordEscrow(marker1, "pay", 751)
	recordEscrow(marker1, "recommit", 300)
	recordEscrow(marker1, "debit", 0)
	recordEscrow(marker1, "debit", 150)
	recordEscrow(marker1, "close", 0)
	recordEscrow(marker1, "pay", 1)

	marker2 := common.HexToHash("0x0000000000000000000000000000000000000000000000000000000000000002")
	if err := OpenEscrowSlot(st, marker2, &EscrowSlot{
		Policy: policyAddr,
		Out:    uint256.NewInt(500),
		Height: 6,
	}); err != nil {
		t.Fatalf("OpenEscrowSlot(marker2): %v", err)
	}
	oldSlot2, ok := ReadEscrowSlot(st, marker2)
	if !ok {
		t.Fatal("missing marker2 slot")
	}
	maxNonceSlot := *oldSlot2
	maxNonceSlot.ActionNonce = math.MaxUint64
	writeEscrowSlot(st, marker2, oldSlot2, &maxNonceSlot)
	recordEscrow(marker2, "debit", 10)
	recordEscrow(marker2, "pay", 500)
	recordEscrow(marker2, "close", 0)

	if err := w.Flush(); err != nil {
		t.Fatal(err)
	}
	if err := f.Close(); err != nil {
		t.Fatal(err)
	}
}
