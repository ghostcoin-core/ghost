// Record live ghost-node RandomX observations for SeedHeight, cacheSet,
// SealValid, verifyHeader, VerifyUncles, and Ghost header layout encoding.
package randomx

import (
	"bytes"
	"errors"
	"fmt"
	"math"
	"math/big"
	"os"
	"testing"
	"time"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus"
	"github.com/ethereum/go-ethereum/consensus/ghostrules"
	"github.com/ethereum/go-ethereum/consensus/misc/eip1559"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/params/vars"
	"github.com/ethereum/go-ethereum/rlp"
	"github.com/ethereum/go-ethereum/trie"
)

func classifyHeaderErr(err error) string {
	switch {
	case err == nil:
		return ".ok"
	case errors.Is(err, consensus.ErrInvalidNumber):
		return ".invalidNumber"
	case errors.Is(err, consensus.ErrUnknownAncestor):
		return ".unknownAncestor"
	case errors.Is(err, consensus.ErrFutureBlock):
		return ".futureBlock"
	case errors.Is(err, ghostrules.ErrTimestampOverflow):
		return ".timestampOverflow"
	case errors.Is(err, ghostrules.ErrTimestampNotAfterParent):
		return ".timestampNotAfterParent"
	case errors.Is(err, errInvalidDifficulty):
		return ".invalidDifficulty"
	case errors.Is(err, errGasLimitAboveMax):
		return ".gasLimitAboveMax"
	case errors.Is(err, errGasLimitBelowMin):
		return ".gasLimitBelowMin"
	case errors.Is(err, errUnsupportedField):
		return ".unsupportedField"
	case errors.Is(err, errMissingTreeRoot):
		return ".missingTreeRoot"
	case errors.Is(err, errInvalidUncleHash):
		return ".invalidUncleHash"
	case errors.Is(err, errInvalidMixDigest):
		return ".invalidMixDigest"
	case errors.Is(err, errInvalidPoW):
		return ".invalidPoW"
	default:
		msg := err.Error()
		switch {
		case len(msg) >= 14 && msg[:14] == "extra-data too":
			return ".extraTooLong"
		case len(msg) >= 15 && msg[:15] == "invalid gasUsed":
			return ".invalidGasUsed"
		case len(msg) >= 17 && msg[:17] == "invalid gas limit":
			return ".invalidGasStep"
		case len(msg) >= 15 && msg[:15] == "invalid baseFee":
			return ".invalidBaseFee"
		case msg == "header is missing baseFee":
			return ".invalidBaseFee"
		}
		return "UNCLASSIFIED:" + msg
	}
}

func TestRecordRandomX(t *testing.T) {
	var out bytes.Buffer
	fmt.Fprintln(&out, "import HeaderVerify")
	fmt.Fprintln(&out, "")
	fmt.Fprintln(&out, "namespace Ghost.RandomX")

	// 1. SeedHeight observations across default (8192, 256), (2048, 64), and (8, 4).
	defaultEngine, err := New(Config{Params: ghostrules.Launch30s()})
	if err != nil {
		t.Fatal(err)
	}
	if defaultEngine.epochLength != DefaultEpochLength || defaultEngine.keyLag != DefaultKeyLag {
		t.Fatalf("unexpected defaults: E=%d L=%d", defaultEngine.epochLength, defaultEngine.keyLag)
	}

	type seedCase struct{ e, l, h uint64 }
	seedInputs := []seedCase{
		// Default (8192, 256): genesis, lag window, transitions, large heights, MaxUint64.
		{8192, 256, 0},
		{8192, 256, 1},
		{8192, 256, 255},
		{8192, 256, 256},
		{8192, 256, 8192},
		{8192, 256, 8447},
		{8192, 256, 8448},
		{8192, 256, 8449},
		{8192, 256, 8450},
		{8192, 256, 16640},
		{8192, 256, 16641},
		{8192, 256, 24832},
		{8192, 256, 24833},
		{8192, 256, 1_000_000},
		{8192, 256, 1 << 60},
		{8192, 256, math.MaxUint64 - 1},
		{8192, 256, math.MaxUint64},
		// Alternative power-of-two schedules (2048, 64) and (8, 4).
		{2048, 64, 0},
		{2048, 64, 2112},
		{2048, 64, 2113},
		{2048, 64, 4160},
		{2048, 64, 4161},
		{2048, 64, 6209},
		{8, 4, 0},
		{8, 4, 12},
		{8, 4, 13},
		{8, 4, 20},
		{8, 4, 21},
	}

	fmt.Fprintln(&out, "")
	fmt.Fprintln(&out, "-- (epochLength, keyLag, height, observedSeedHeight)")
	fmt.Fprintln(&out, "def observedSeeds : List (Nat × Nat × Nat × Nat) := [")
	for i, c := range seedInputs {
		got := SeedHeight(c.h, c.e, c.l)
		if c.e == DefaultEpochLength && c.l == DefaultKeyLag && defaultEngine.seedHeight(c.h) != got {
			t.Fatalf("engine.seedHeight(%d) disagreed with SeedHeight", c.h)
		}
		sep := ","
		if i == len(seedInputs)-1 {
			sep = ""
		}
		fmt.Fprintf(&out, "  (%d, %d, %d, %d)%s\n", c.e, c.l, c.h, got, sep)
	}
	fmt.Fprintln(&out, "]")

	// 2. Live cacheSet observations: protected epoch keys + historical churn, and plain LRU eviction.
	fmt.Fprintln(&out, "")
	fmt.Fprintln(&out, "-- Protected-recent trace: (keyId, residentCount, hotPresent, olderPresent, builds, frees)")
	fmt.Fprintln(&out, "def observedProtectedCache : List (Nat × Nat × Bool × Bool × Nat × Nat) := [")
	pset := newCacheSet(maxCaches, 0)
	pset.build = func(rxFlags, []byte) (*rxCache, error) { return nil, nil }
	hotKey, olderKey := common.Hash{1}, common.Hash{2}
	pset.protect(recentKeys{count: 2, keys: [2]common.Hash{hotKey, olderKey}})
	protectedSeq := []byte{1, 2, 10, 11, 12, 13, 1, 2}
	for i, kid := range protectedSeq {
		e, err := pset.acquire(common.Hash{kid})
		if err != nil {
			t.Fatal(err)
		}
		pset.release(e)
		res := pset.resident()
		if len(res) > maxCaches {
			t.Fatalf("cache overflow: %d > %d", len(res), maxCaches)
		}
		sep := ","
		if i == len(protectedSeq)-1 {
			sep = ""
		}
		fmt.Fprintf(&out, "  (%d, %d, %t, %t, %d, %d)%s\n",
			kid, len(res), res[hotKey], res[olderKey], pset.builds, pset.frees, sep)
	}
	fmt.Fprintln(&out, "]")

	// Plain LRU trace: acquire 1,2,3 (release all in order), hit 1 so 2 is oldest free, acquire 4 -> evicts 2.
	lset := newCacheSet(maxCaches, 0)
	lset.build = func(rxFlags, []byte) (*rxCache, error) { return nil, nil }
	for _, kid := range []byte{1, 2, 3, 1, 4} {
		e, err := lset.acquire(common.Hash{kid})
		if err != nil {
			t.Fatal(err)
		}
		lset.release(e)
	}
	lres := lset.resident()
	fmt.Fprintf(&out, "\n-- Plain LRU after [1, 2, 3, 1, 4]: (count, has1, has2, has3, has4)\n")
	fmt.Fprintf(&out, "def observedPlainLRU : Nat × Bool × Bool × Bool × Bool := (%d, %t, %t, %t, %t)\n",
		len(lres), lres[common.Hash{1}], lres[common.Hash{2}], lres[common.Hash{3}], lres[common.Hash{4}])

	// 3. Live SealValid observations on exact target boundaries.
	max256 := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 256), big.NewInt(1))
	toHash32 := func(v *big.Int) [32]byte {
		var h [32]byte
		if v.Sign() < 0 || v.Cmp(max256) > 0 {
			t.Fatalf("hash out of 256-bit range: %v", v)
		}
		v.FillBytes(h[:])
		return h
	}
	type sealObs struct {
		val  *big.Int
		diff *big.Int
		ok   bool
	}
	var sealList []sealObs
	addSeal := func(v, d *big.Int) {
		ok := ghostrules.SealValid(toHash32(v), d)
		sealList = append(sealList, sealObs{new(big.Int).Set(v), new(big.Int).Set(d), ok})
	}
	addSeal(big.NewInt(0), big.NewInt(0))
	addSeal(big.NewInt(1), big.NewInt(0))
	addSeal(big.NewInt(0), big.NewInt(1))
	addSeal(max256, big.NewInt(1))
	for _, d := range []*big.Int{
		big.NewInt(16),
		big.NewInt(1 << 17),
		big.NewInt(1 << 24),
		big.NewInt(1 << 25),
	} {
		target := ghostrules.SealTarget(d)
		if target == nil {
			t.Fatalf("nil target for difficulty %v", d)
		}
		addSeal(big.NewInt(0), d)
		addSeal(new(big.Int).Sub(target, big.NewInt(1)), d)
		addSeal(target, d)
		addSeal(new(big.Int).Add(target, big.NewInt(1)), d)
		addSeal(max256, d)
	}
	fmt.Fprintln(&out, "")
	fmt.Fprintln(&out, "-- (sealValue, difficulty, observedSealValid)")
	fmt.Fprintln(&out, "def observedSeals : List (Nat × Nat × Bool) := [")
	for i, s := range sealList {
		sep := ","
		if i == len(sealList)-1 {
			sep = ""
		}
		fmt.Fprintf(&out, "  (%s, %s, %t)%s\n", s.val.String(), s.diff.String(), s.ok, sep)
	}
	fmt.Fprintln(&out, "]")

	// 4. Live verifyHeader, VerifyUncles, and Ghost RLP layout observations.
	params := ghostrules.Launch30s()
	engine, err := New(Config{Params: params})
	if err != nil {
		t.Fatal(err)
	}
	cfg := testConfig()
	coin, data, marker := common.Hash{11}, common.Hash{12}, common.Hash{13}
	genesisTime := uint64(1_700_000_000)
	parentGas := uint64(29_000_000)
	parent := &types.Header{
		Number:         big.NewInt(0),
		GasLimit:       parentGas,
		GasUsed:        14_500_000,
		Time:           genesisTime,
		Difficulty:     new(big.Int).Set(params.StartDifficulty),
		BaseFee:        big.NewInt(vars.InitialBaseFee),
		UncleHash:      types.EmptyUncleHash,
		CoinTreeRoot:   &coin,
		DataTreeRoot:   &data,
		DataMarkerRoot: &marker,
	}
	setLookupFields(parent)
	reader := newTestReader(cfg, parent)
	now := genesisTime + 30
	expectedBaseFee := eip1559.CalcBaseFee(cfg, parent)
	expectedDiff := params.RequiredDifficulty(genesisTime, 1, genesisTime+30)

	makeValid := func() *types.Header {
		h := &types.Header{
			ParentHash:     parent.Hash(),
			UncleHash:      types.EmptyUncleHash,
			Difficulty:     new(big.Int).Set(expectedDiff),
			Number:         big.NewInt(1),
			GasLimit:       parentGas,
			GasUsed:        21_000,
			Time:           genesisTime + 30,
			Extra:          []byte("ghost"),
			MixDigest:      common.Hash{},
			BaseFee:        new(big.Int).Set(expectedBaseFee),
			CoinTreeRoot:   &coin,
			DataTreeRoot:   &data,
			DataMarkerRoot: &marker,
		}
		setLookupFields(h)
		return h
	}

	// Confirm the valid header passes RLP encoding and strict DecodeGhostHeader (23 items).
	validHdr := makeValid()
	encoded, err := rlp.EncodeToBytes(validHdr)
	if err != nil {
		t.Fatalf("EncodeToBytes(validHdr): %v", err)
	}
	if _, err := types.DecodeGhostHeader(encoded); err != nil {
		t.Fatalf("DecodeGhostHeader(validHdr): %v", err)
	}

	// Confirm VerifyUncles accepts 0 uncles and rejects 1 or 2 uncles.
	fmt.Fprintln(&out, "")
	fmt.Fprintln(&out, "-- (uncleCount, observedAccepted)")
	fmt.Fprintln(&out, "def observedUncles : List (Nat × Bool) := [")
	uncleSets := [][]*types.Header{nil, {parent}, {parent, parent}}
	for i, us := range uncleSets {
		blk := types.NewBlock(validHdr, nil, us, nil, trie.NewStackTrie(nil))
		ok := engine.VerifyUncles(nil, blk) == nil
		sep := ","
		if i == len(uncleSets)-1 {
			sep = ""
		}
		fmt.Fprintf(&out, "  (%d, %t)%s\n", len(us), ok, sep)
	}
	fmt.Fprintln(&out, "]")

	// Observe sealDelay at exact future-drift boundaries.
	engine.now = func() time.Time { return time.Unix(int64(now), 0) }
	delayInputs := []uint64{0, params.FutureDrift, now, now + params.FutureDrift, now + params.FutureDrift + 1, now + params.FutureDrift + 60, now + params.FutureDrift + 120}
	fmt.Fprintln(&out, "")
	fmt.Fprintln(&out, "-- (timestamp, now, observedDelaySeconds)")
	fmt.Fprintln(&out, "def observedSealDelays : List (Nat × Nat × Nat) := [")
	for i, ts := range delayInputs {
		d := uint64(engine.sealDelay(ts) / time.Second)
		sep := ","
		if i == len(delayInputs)-1 {
			sep = ""
		}
		fmt.Fprintf(&out, "  (%d, %d, %d)%s\n", ts, now, d, sep)
	}
	fmt.Fprintln(&out, "]")

	type hdrCase struct {
		tag    string
		mutate func(*types.Header)
		// Mirror fields recorded into Lean HeaderRow:
		number        uint64
		parentMatch   bool
		extraLen      uint64
		time          uint64
		difficulty    uint64
		gasLimit      uint64
		gasUsed       uint64
		hasBaseFee    bool
		baseFee       uint64
		hasDisabled   bool
		ghostCount    uint64
		uncleEmpty    bool
		mixZero       bool
	}

	baseRow := func(tag string, mutate func(*types.Header)) hdrCase {
		h := makeValid()
		if mutate != nil {
			mutate(h)
		}
		disabled := h.WithdrawalsHash != nil || h.BlobGasUsed != nil || h.ExcessBlobGas != nil || h.ParentBeaconRoot != nil
		var gcount uint64
		for _, p := range []*common.Hash{h.CoinTreeRoot, h.DataTreeRoot, h.DataMarkerRoot, h.CoinLookupRoot, h.DataLookupRoot, h.CoinMarkerRoot, h.LookupDigest} {
			if p != nil {
				gcount++
			}
		}
		var bf uint64
		if h.BaseFee != nil {
			bf = h.BaseFee.Uint64()
		}
		return hdrCase{
			tag:         tag,
			mutate:      mutate,
			number:      h.Number.Uint64(),
			parentMatch: h.ParentHash == parent.Hash(),
			extraLen:    uint64(len(h.Extra)),
			time:        h.Time,
			difficulty:  h.Difficulty.Uint64(),
			gasLimit:    h.GasLimit,
			gasUsed:     h.GasUsed,
			hasBaseFee:  h.BaseFee != nil,
			baseFee:     bf,
			hasDisabled: disabled,
			ghostCount:  gcount,
			uncleEmpty:  h.UncleHash == types.EmptyUncleHash,
			mixZero:     h.MixDigest == (common.Hash{}),
		}
	}

	stepLimit := parentGas / vars.GasLimitBoundDivisor // 28320
	withdraw := common.Hash{0xaa}
	cases := []hdrCase{
		baseRow("valid", nil),
		baseRow("maxGasStepAllowed", func(h *types.Header) { h.GasLimit = parentGas + stepLimit - 1 }),
		baseRow("wrongNumber", func(h *types.Header) { h.Number = big.NewInt(2) }),
		baseRow("wrongParentHash", func(h *types.Header) { h.ParentHash = common.Hash{0xfe} }),
		baseRow("extraTooLong", func(h *types.Header) { h.Extra = make([]byte, vars.MaximumExtraDataSize+1) }),
		baseRow("timeEqualParent", func(h *types.Header) { h.Time = genesisTime }),
		baseRow("timeOverflow", func(h *types.Header) { h.Time = 1 << 63 }),
		baseRow("timeFutureDrift", func(h *types.Header) { h.Time = now + params.FutureDrift + 1 }),
		baseRow("wrongDifficulty", func(h *types.Header) { h.Difficulty = new(big.Int).Add(expectedDiff, big.NewInt(1)) }),
		baseRow("zeroDifficulty", func(h *types.Header) { h.Difficulty = big.NewInt(0) }),
		baseRow("gasAboveMax", func(h *types.Header) { h.GasLimit = ghost.MaxBlockGasLimit + 1 }),
		baseRow("gasBelowMin", func(h *types.Header) { h.GasLimit = ghost.MinBlockGasLimit - 1 }),
		baseRow("gasUsedOverLimit", func(h *types.Header) { h.GasUsed = h.GasLimit + 1 }),
		baseRow("gasStepTooLarge", func(h *types.Header) { h.GasLimit = parentGas + stepLimit }),
		baseRow("wrongBaseFee", func(h *types.Header) { h.BaseFee = big.NewInt(vars.InitialBaseFee + 1) }),
		baseRow("missingBaseFee", func(h *types.Header) { h.BaseFee = nil }),
		baseRow("disabledWithdrawals", func(h *types.Header) { h.WithdrawalsHash = &withdraw }),
		baseRow("missingLookupDigest", func(h *types.Header) { h.LookupDigest = nil }),
		baseRow("nonEmptyUncleHash", func(h *types.Header) { h.UncleHash = common.Hash{0x01} }),
		baseRow("nonZeroMixDigest", func(h *types.Header) { h.MixDigest = common.Hash{0x02} }),
	}

	fmt.Fprintln(&out, "")
	fmt.Fprintf(&out, "def observedParentTime : Nat := %d\n", genesisTime)
	fmt.Fprintf(&out, "def observedNow : Nat := %d\n", now)
	fmt.Fprintf(&out, "def observedParentGas : Nat := %d\n", parentGas)
	fmt.Fprintf(&out, "def observedExpectedDiff : Nat := %s\n", expectedDiff.String())
	fmt.Fprintf(&out, "def observedExpectedBaseFee : Nat := %s\n", expectedBaseFee.String())
	fmt.Fprintln(&out, "")
	fmt.Fprintln(&out, "def observedHeaderChecks : List ObservedHeaderRow := [")
	for i, c := range cases {
		h := makeValid()
		if c.mutate != nil {
			c.mutate(h)
		}
		err := engine.verifyHeader(reader, h, parent, false, common.Hash{}, now)
		res := classifyHeaderErr(err)
		if len(res) > 0 && res[0] != '.' {
			t.Fatalf("case %s produced unclassified error: %s", c.tag, res)
		}
		sep := ","
		if i == len(cases)-1 {
			sep = ""
		}
		fmt.Fprintf(&out, "  ⟨%d, %t, %d, %d, %d, %d, %d, %t, %d, %t, %d, %t, %t, %s⟩%s\n",
			c.number, c.parentMatch, c.extraLen, c.time, c.difficulty, c.gasLimit, c.gasUsed,
			c.hasBaseFee, c.baseFee, c.hasDisabled, c.ghostCount, c.uncleEmpty, c.mixZero, res, sep)
	}
	fmt.Fprintln(&out, "]")
	fmt.Fprintln(&out, "")
	fmt.Fprintln(&out, "end Ghost.RandomX")

	if err := os.WriteFile(os.Getenv("GHOST_RANDOMX_RECORD"), out.Bytes(), 0600); err != nil {
		t.Fatal(err)
	}
}
