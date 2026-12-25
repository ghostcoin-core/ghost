// Compiled only in a test overlay of the selected node.
package ghostpool

import (
	"errors"
	"fmt"
	"math/big"
	"os"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/ghostpriv/ghostprivtest"
	"github.com/ethereum/go-ethereum/core/txpool"
	"github.com/ethereum/go-ethereum/core/txpool/blobpool"
	"github.com/ethereum/go-ethereum/core/txpool/legacypool"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/params/types/genesisT"
)

type panicErrVerifier struct{ err error }

func (panicErrVerifier) VerifiesPreimage() bool { return true }
func (v panicErrVerifier) VerifyReveal(*ghostpriv.VerifyInputs, []byte) error {
	return v.err
}

type noPreimageVerifier struct{}

func (noPreimageVerifier) VerifyReveal(*ghostpriv.VerifyInputs, []byte) error { return nil }

type gatedBadRevealVerifier struct {
	badHash common.Hash
	started chan struct{}
	release chan struct{}
	once    sync.Once
}

func (v *gatedBadRevealVerifier) VerifyReveal(in *ghostpriv.VerifyInputs, proof []byte) error {
	if len(proof) > 0 && proof[0] == 0xee {
		v.once.Do(func() { close(v.started) })
		<-v.release
		return errors.New("forced invalid reveal proof")
	}
	return ghostprivtest.Verifier{}.VerifyReveal(in, proof)
}

type countingBundleVerifier struct {
	ghostprivtest.Verifier
	roots atomic.Int64
}

func (v *countingBundleVerifier) VerifyBundle(in *ghostpriv.BundleInputs, proof []byte) error {
	v.roots.Add(1)
	return v.Verifier.VerifyBundle(in, proof)
}

func makePreimageInput(t *testing.T, chainID uint64, genesis common.Hash, policy common.Address, valid bool) []byte {
	t.Helper()
	p := &ghostpriv.Preimage{Y: ghostpriv.PreimageY(common.Hash{0x42})}
	p.Context[0] = 0x0c
	p.Proof = ghostprivtest.PreimageProof(p.BindingDigest(chainID, genesis, policy))
	if !valid {
		p.Proof[40] = 0x01
	}
	input, err := p.MarshalBinary()
	if err != nil {
		t.Fatal(err)
	}
	return input
}

func TestTxPoolRecordRows(t *testing.T) {
	// 1. Live subpool routing across all 13 transaction types.
	fRoute := newRootFixture(t)
	signer := types.NewGhostAccountSigner(types.LatestSigner(fRoute.gspec.Config), fRoute.genesis.Hash())
	cfg := legacypool.DefaultConfig
	cfg.Journal = ""
	legacy := legacypool.New(cfg, fRoute.chain)
	gp := fRoute.newPool()
	bp := &blobpool.BlobPool{}
	mainPool, err := txpool.New(cfg.PriceLimit, fRoute.chain, []txpool.SubPool{legacy, gp})
	if err != nil {
		t.Fatal(err)
	}
	defer mainPool.Close()

	toAddr := common.HexToAddress("0x00000000000000000000000000000000000000bb")
	validAcc := signAccountTransfer(signer, poolKey, 2, &toAddr, big.NewInt(1),
		big.NewInt(1_000_000_000), big.NewInt(100_000_000_000), 30_000+accountTxExtraGas, nil)
	probes := []*types.Transaction{
		types.NewTx(&types.LegacyTx{}),
		types.NewTx(&types.AccessListTx{}),
		types.NewTx(&types.DynamicFeeTx{}),
		types.NewTx(&types.BlobTx{}),
		types.NewTx(&types.GhostRevealTx{}),
		types.NewTx(&types.GhostDataRevealTx{}),
		validAcc,
		types.NewTx(&types.GhostPolicyRevealTx{}),
		types.NewTx(&types.GhostPolicyActionTx{}),
		types.NewTx(&types.GhostBundleTx{}),
		types.NewTx(&types.GhostPublicRootTx{}),
		types.NewTx(&types.GhostBindingTx{}),
		types.NewTx(&types.GhostDirectRevealTx{}),
	}
	valOpts := &txpool.ValidationOptions{
		Config:             fRoute.gspec.Config,
		MaxSize:            ghost.AccountTxMaxBytes,
		MinTip:             big.NewInt(1),
		AcceptGhostAccount: true,
		ProofTxs:           true,
	}
	head := fRoute.chain.CurrentBlock()
	var routingRows []string
	for _, tx := range probes {
		typ := tx.Type()
		var cCode string
		cerr := types.CheckTxType(tx)
		switch {
		case cerr == nil:
			cCode = ".accepted"
		case errors.Is(cerr, types.ErrSecp256k1TxType):
			cCode = ".secp256k1Refused"
		default:
			cCode = ".unsupported"
		}
		lOk := legacy.Filter(tx)
		gOk := gp.Filter(tx)
		bOk := bp.Filter(tx)
		ftOk := mainPool.FilterType(typ)
		verr := txpool.ValidateTransaction(tx, head, signer, valOpts)
		var vCode string
		switch {
		case verr == nil:
			vCode = ".ok"
		case errors.Is(verr, types.ErrSecp256k1TxType):
			vCode = ".secp256k1Refused"
		default:
			vCode = ".unsupported"
		}
		// Verify TxPool.Add directly refuses 0x57, 0x58, and legacy types with ErrTxTypeNotSupported.
		if !lOk && !gOk {
			if addErr := mainPool.Add([]*types.Transaction{tx}, true, true)[0]; !errors.Is(addErr, core.ErrTxTypeNotSupported) {
				t.Fatalf("type %#x: TxPool.Add error %v, want ErrTxTypeNotSupported", typ, addErr)
			}
		}
		routingRows = append(routingRows, fmt.Sprintf("  (%d, %s, %t, %t, %t, %t, %s)",
			typ, cCode, lOk, gOk, bOk, ftOk, vCode))
	}

	// 2. Live public-root (0x56) count bound, state check, and non-retention observations.
	observedMinBindingGas := minBindingTxGas()
	observedMaxBundleCap := types.GhostBundleGasCapacity(ghost.MaxBlockGasLimit)
	fRoot := newRootFixture(t)
	rv := new(rootVerifier)
	pRoot := fRoot.newCountedPool(fRoot.chain, rv)
	chainID := fRoot.gspec.Config.GetChainID().Uint64()
	id := poolMLDSAKeyHash()
	_, _, stranger := testAccount(0x7e)

	var publicRootRows []string
	recordPR := func(name string, count int, stateOk bool, ans string, peer string, tx *types.Transaction, wantErr error) {
		rv.roots.Store(0)
		pRoot.mu.RLock()
		beforeFail := 0
		if b, ok := pRoot.peers[peer]; ok {
			beforeFail = b.failed
		}
		pRoot.mu.RUnlock()
		err := addOne(pRoot, peer, tx)
		if !errors.Is(err, wantErr) {
			t.Fatalf("public root %s: err %v, want %v", name, err, wantErr)
		}
		calls := rv.roots.Load()
		held := pRoot.Has(tx.Hash())
		pRoot.mu.RLock()
		afterFail := 0
		if b, ok := pRoot.peers[peer]; ok {
			afterFail = b.failed
		}
		pRoot.mu.RUnlock()
		charged := afterFail > beforeFail
		var vName string
		switch wantErr {
		case ghostpriv.ErrPublicRootCount:
			vName = ".errCount"
		case ghostpriv.ErrPublicKeyIdentity:
			vName = ".errStateBinding"
		case ghostpriv.ErrPublicRootProof:
			vName = ".errProof"
		case ErrPublicRootNotPooled:
			vName = ".errNotPooled"
		case ghostpriv.ErrPublicRootUnsupported:
			vName = ".errUnsupported"
		default:
			t.Fatalf("unmapped wantErr %v", wantErr)
		}
		publicRootRows = append(publicRootRows, fmt.Sprintf("  (%d, %d, %t, %s, %s, %t, %t, %t)",
			fRoot.chain.CurrentBlock().GasLimit, count, stateOk, ans, vName, calls > 0, charged, held))
	}

	limitCount := int(fRoot.chain.CurrentBlock().GasLimit / observedMinBindingGas)
	tooMany := make([]types.GhostBinding, limitCount+1)
	for i := range tooMany {
		tooMany[i] = rootBinding(poolAddr, id, 100+i)
	}
	recordPR("over-limit", limitCount+1, true, ".valid", "pr-over",
		fRoot.publicRoot(chainID, nil, tooMany...), ghostpriv.ErrPublicRootCount)
	recordPR("missing-state", 1, false, ".valid", "pr-state",
		fRoot.publicRoot(chainID, badProof(), rootBinding(stranger, id, 1)), ghostpriv.ErrPublicKeyIdentity)
	recordPR("invalid-proof", 1, true, ".invalidProof", "pr-bad",
		fRoot.publicRoot(chainID, badProof(), rootBinding(poolAddr, id, 2)), ghostpriv.ErrPublicRootProof)
	recordPR("valid-not-pooled", 2, true, ".valid", "pr-ok",
		fRoot.publicRoot(chainID, nil, rootBinding(poolAddr, id, 3), rootBinding(poolAddr, id, 4)), ErrPublicRootNotPooled)
	pRoot.verifier = func() ghostpriv.Verifier { return revealsOnly{} }
	recordPR("unsupported-verifier", 1, true, ".unsupported", "pr-unsup",
		fRoot.publicRoot(chainID, badProof(), rootBinding(poolAddr, id, 5)), ghostpriv.ErrPublicRootUnsupported)
	pRoot.verifier = func() ghostpriv.Verifier { return rv }

	// Also verify a 32-reveal bundle exceeding 30M gas is refused before verification.
	fBun := newFixture(t, 1, nil)
	bv := new(countingBundleVerifier)
	pBun := fBun.newCountedPool(fBun.chain, bv)
	fee := fBun.windowFee(2)
	overReveals := make([]*ghostpriv.Reveal, 32)
	for i := range overReveals {
		overReveals[i] = fBun.bundledReveal(testMarker(100+i), fee)
	}
	overBundle := bundleTx(t, fBun.bundleOf(overReveals...))
	if err := addOne(pBun, "bun-peer", overBundle); !errors.Is(err, txpool.ErrGasLimit) || bv.roots.Load() != 0 || pBun.Has(overBundle.Hash()) {
		t.Fatalf("over-gas bundle: err=%v roots=%d held=%v", err, bv.roots.Load(), pBun.Has(overBundle.Hash()))
	}

	// 3. Live ProofGate verifier panic isolation and CheckProofTxSize observations.
	gateGenesis := common.HexToHash("0x9e6e515e000000000000000000000000000000000000000000000000000000bb")
	gatePolicy := common.HexToAddress("0x00000000000000000000000000000000c0ffee10")
	goodInput := makePreimageInput(t, chainID, gateGenesis, gatePolicy, true)
	badInput := makePreimageInput(t, chainID, gateGenesis, gatePolicy, false)
	mkGateTx := func(nonce uint64, to *common.Address, data []byte) *types.Transaction {
		return types.NewTx(&types.GhostAccountTx{
			ChainID:   new(big.Int).SetUint64(chainID),
			Nonce:     nonce,
			GasTipCap: big.NewInt(1),
			GasFeeCap: big.NewInt(1),
			Gas:       ghost.MaxBlockGasLimit,
			To:        to,
			Value:     new(big.Int),
			Data:      data,
		})
	}

	var proofGateRows []string
	runGateCase := func(outcome string, v ghostpriv.Verifier, input []byte, wantErr error) {
		g := txpool.NewProofGate(chainID, gateGenesis, v)
		tx1 := mkGateTx(1, &gatePolicy, input)
		sender := common.HexToAddress("0x000000000000000000000000000000005e000001")
		err1 := g.Check(txpool.SigFromPeer, common.Hash{0x11}, 10, sender, tx1)
		if wantErr == nil {
			if err1 != nil {
				t.Fatalf("gate %s: unexpected err %v", outcome, err1)
			}
		} else if !errors.Is(err1, wantErr) {
			t.Fatalf("gate %s: err %v, want %v", outcome, err1, wantErr)
		}
		charged := txpool.ProofCharged(err1)
		rejected := g.Rejected(tx1.Hash())
		passed := g.Passed(tx1.Hash())
		// Check whether sender is barred at block 10 + 31 (still within 32-block bar).
		errBar := g.Check(txpool.SigFromPeer, common.Hash{0x12}, 10+ghost.ProofSenderBarBlocks-1, sender, mkGateTx(2, &gatePolicy, goodInput))
		barredAt31 := errors.Is(errBar, txpool.ErrProofSenderBarred)
		// Check that any bar lifts at block 10 + 32.
		errLift := g.Check(txpool.SigFromPeer, common.Hash{0x13}, 10+ghost.ProofSenderBarBlocks, sender, mkGateTx(3, &gatePolicy, goodInput))
		barredAt32 := errors.Is(errLift, txpool.ErrProofSenderBarred)
		var vCode string
		switch wantErr {
		case nil:
			vCode = ".accepted"
		case txpool.ErrProofUnsupported:
			vCode = ".errProofUnsupported"
		case txpool.ErrProofFailed:
			vCode = ".errProofFailed"
		default:
			t.Fatalf("unmapped gate err %v", wantErr)
		}
		proofGateRows = append(proofGateRows, fmt.Sprintf("  (%s, %s, %t, %t, %t, %t, %t)",
			outcome, vCode, charged, rejected, passed, barredAt31, barredAt32))
	}
	runGateCase(".verifierPanic", panicErrVerifier{ghostpriv.ErrVerifierPanic}, goodInput, txpool.ErrProofUnsupported)
	runGateCase(".verifierPanic", panicErrVerifier{errors.New("verifier panicked: out of bounds")}, goodInput, txpool.ErrProofUnsupported)
	runGateCase(".statementUnsupported", noPreimageVerifier{}, goodInput, txpool.ErrProofUnsupported)
	runGateCase(".badProof", ghostprivtest.Verifier{}, badInput, txpool.ErrProofFailed)
	runGateCase(".ok", ghostprivtest.Verifier{}, goodInput, nil)

	// Size-class observations via live CheckProofTxSize.
	var proofSizeRows []string
	recordSize := func(tx *types.Transaction) {
		err := txpool.CheckProofTxSize(tx)
		charged := txpool.ProofCharged(err)
		var code string
		switch {
		case err == nil && tx.Size() <= ghost.AccountTxMaxBytes:
			code = ".ordinaryOk"
		case err == nil:
			code = ".proofClassProvisional"
		case errors.Is(err, txpool.ErrProofTxOversized):
			code = ".proofTxOversized"
		default:
			code = ".oversizedData"
		}
		proofSizeRows = append(proofSizeRows, fmt.Sprintf("  (%d, %t, %d, %d, %s, %t)",
			tx.Type(), tx.To() != nil, tx.Size(), len(tx.Data()), code, charged))
	}
	recordSize(mkGateTx(10, &gatePolicy, make([]byte, 100)))
	recordSize(mkGateTx(11, &gatePolicy, goodInput))
	recordSize(mkGateTx(12, &gatePolicy, make([]byte, 200_000)))
	recordSize(mkGateTx(13, nil, goodInput))
	recordSize(mkGateTx(14, &gatePolicy, make([]byte, ghost.ProofTxMaxBytes+1024)))

	// 4. Live marker squatting, duplicate marker, and canonical spend observations.
	fMk := newSpec(t)
	winner := fMk.reveal(testMarker(30), recipient(1), 2)
	loser := fMk.reveal(testMarker(30), recipient(2), 2)
	fMk.generate(2, func(i int, b *core.BlockGen) {
		if i == 1 {
			b.AddTx(winner)
		}
	})
	pMk := fMk.newPool()

	// 4a: Bad-proof reveal cannot occupy marker; honest reveal for same marker succeeds.
	badRev := fMk.unproven(testMarker(10), fMk.windowFee(2), *fMk.genesis.Header().CoinTreeRoot)
	goodRev := fMk.reveal(testMarker(10), recipient(10), 2)
	errBadRev := addOne(pMk, "mk-bad", badRev)
	if !errors.Is(errBadRev, ghostpriv.ErrRevealProof) || pMk.Has(badRev.Hash()) {
		t.Fatalf("bad reveal: err=%v held=%v", errBadRev, pMk.Has(badRev.Hash()))
	}
	errGoodRev := addOne(pMk, "mk-good", goodRev)
	if errGoodRev != nil || !pMk.Has(goodRev.Hash()) {
		t.Fatalf("honest reveal after bad proof: err=%v held=%v", errGoodRev, pMk.Has(goodRev.Hash()))
	}

	// 4b: Concurrent slow invalid reveal in-flight does not block honest reveal on same marker.
	slowEnv := fMk.reveal(testMarker(11), recipient(11), 2).GhostRevealEnvelope()
	// Flip proof byte 0 (after 190-byte header + 1-byte type) to trigger slow invalid proof.
	slowEnv[1+190] = 0xee
	slowBad, err := types.NewGhostRevealTx(slowEnv)
	if err != nil {
		t.Fatal(err)
	}
	honest11 := fMk.reveal(testMarker(11), recipient(12), 2)
	gv := &gatedBadRevealVerifier{badHash: slowBad.Hash(), started: make(chan struct{}), release: make(chan struct{})}
	pMk.verifier = func() ghostpriv.Verifier { return gv }
	release := sync.OnceFunc(func() { close(gv.release) })
	defer release()
	const timeout = 10 * time.Second
	badDone := make(chan error, 1)
	go func() { badDone <- addOne(pMk, "mk-slow", slowBad) }()
	select {
	case <-gv.started:
	case err := <-badDone:
		t.Fatalf("slow submission returned before verification: %v", err)
	case <-time.After(timeout):
		t.Fatal("slow verification did not start")
	}
	honestDone := make(chan error, 1)
	go func() { honestDone <- addOne(pMk, "mk-fast", honest11) }()
	var errHonestConcurrent, errSlowFinish error
	select {
	case errHonestConcurrent = <-honestDone:
	case <-time.After(timeout):
		t.Fatal("honest submission blocked during slow verification")
	}
	release()
	select {
	case errSlowFinish = <-badDone:
	case <-time.After(timeout):
		t.Fatal("slow submission did not finish after release")
	}
	pMk.verifier = ghostpriv.ActiveVerifier
	if errHonestConcurrent != nil || !pMk.Has(honest11.Hash()) || pMk.Has(slowBad.Hash()) || errSlowFinish == nil {
		t.Fatalf("concurrent anti-squat: honest=%v heldHonest=%v heldBad=%v slow=%v",
			errHonestConcurrent, pMk.Has(honest11.Hash()), pMk.Has(slowBad.Hash()), errSlowFinish)
	}

	// 4c: Duplicate valid reveal for already-held marker returns ErrMarkerPending, count unchanged.
	countBeforeDup, _ := pMk.Stats()
	dupRev := fMk.reveal(testMarker(10), recipient(99), 2)
	errDup := addOne(pMk, "mk-dup", dupRev)
	countAfterDup, _ := pMk.Stats()
	if !errors.Is(errDup, ErrMarkerPending) || pMk.Has(dupRev.Hash()) || !pMk.Has(goodRev.Hash()) || countAfterDup != countBeforeDup {
		t.Fatalf("duplicate marker: err=%v count %d->%d", errDup, countBeforeDup, countAfterDup)
	}

	// 4d: Canonical spend in block 2 drops held loser on Reset and rejects new reveal for spent marker.
	if err := addOne(pMk, "mk-loser", loser); err != nil || !pMk.Has(loser.Hash()) {
		t.Fatalf("admit loser before block 2: err=%v", err)
	}
	oldHead := fMk.chain.CurrentBlock()
	fMk.insert(2)
	fMk.reset(pMk, oldHead)
	loserStillHeld := pMk.Has(loser.Hash())
	errSpentNew := addOne(pMk, "", fMk.reveal(testMarker(30), recipient(44), 3))
	if loserStillHeld || !errors.Is(errSpentNew, ghostpriv.ErrRevealMarker) {
		t.Fatalf("spent canonical marker: loserHeld=%v errNew=%v", loserStillHeld, errSpentNew)
	}

	// 5. Live capacity (GhostPool 16 reveals), LegacyPool price-bump replacement, and priority eviction.
	fCap := newFixture(t, 1, nil)
	pCap := fCap.newPool()
	for i := 0; i < MaxReveals; i++ {
		if err := addOne(pCap, "", fCap.reveal(testMarker(200+i), recipient(i+1), 2)); err != nil {
			t.Fatalf("fill reveal %d: %v", i, err)
		}
	}
	errOverflow := addOne(pCap, "", fCap.reveal(testMarker(250), recipient(50), 2))
	capCount, _ := pCap.Stats()
	pCap.mu.RLock()
	capBytes := pCap.bytes
	pCap.mu.RUnlock()
	if !errors.Is(errOverflow, ErrPoolFull) || capCount != MaxReveals || capBytes > MaxBytes {
		t.Fatalf("ghostpool cap: err=%v count=%d bytes=%d", errOverflow, capCount, capBytes)
	}

	// LegacyPool replacement (PriceBump=10) and full-pool priority eviction.
	fLeg := newSpec(t)
	k1, _, a1 := testAccount(0x31)
	k2, _, a2 := testAccount(0x32)
	k3, _, a3 := testAccount(0x33)
	k4, _, a4 := testAccount(0x34)
	k5, _, a5 := testAccount(0x35)
	k6, _, a6 := testAccount(0x36)
	k7, _, a7 := testAccount(0x37)
	fLeg.gspec.Alloc = genesisT.GenesisAlloc{
		poolAddr: {Balance: new(big.Int).Mul(oneGhost, big.NewInt(100))},
		a1:       {Balance: new(big.Int).Mul(oneGhost, big.NewInt(100))},
		a2:       {Balance: new(big.Int).Mul(oneGhost, big.NewInt(100))},
		a3:       {Balance: new(big.Int).Mul(oneGhost, big.NewInt(100))},
		a4:       {Balance: new(big.Int).Mul(oneGhost, big.NewInt(100))},
		a5:       {Balance: new(big.Int).Mul(oneGhost, big.NewInt(100))},
		a6:       {Balance: new(big.Int).Mul(oneGhost, big.NewInt(100))},
		a7:       {Balance: new(big.Int).Mul(oneGhost, big.NewInt(100))},
	}
	fLeg.genesis = core.GenesisToBlock(fLeg.gspec, nil)
	fLeg.generate(1, nil)
	lSigner := types.NewGhostAccountSigner(types.LatestSigner(fLeg.gspec.Config), fLeg.genesis.Hash())

	lCfg := legacypool.DefaultConfig
	lCfg.Journal = ""
	lCfg.NoLocals = true
	lCfg.PriceBump = 10
	lCfg.PriceLimit = 1
	lCfg.GlobalSlots = 4
	lCfg.GlobalQueue = 1
	lCfg.AccountSlots = 1
	lCfg.AccountQueue = 1
	lp := legacypool.New(lCfg, fLeg.chain)
	if err := lp.Init(lCfg.PriceLimit, fLeg.chain.CurrentBlock(), func(common.Address, bool) error { return nil }); err != nil {
		t.Fatal(err)
	}
	defer lp.Close()

	baseFee := fLeg.chain.CurrentBlock().BaseFee
	if baseFee == nil {
		baseFee = big.NewInt(1_000_000_000)
	}
	feeAt := func(mult int64) (*big.Int, *big.Int) {
		// Use round values well above baseFee so 10% bump arithmetic is exact.
		v := big.NewInt(mult * 1_000_000_000)
		return v, v
	}
	txGas := uint64(30_000) + accountTxExtraGas

	// Insert initial tx from a1 at (100 Gwei, 100 Gwei).
	t100, f100 := feeAt(100)
	txA1 := signAccountTransfer(lSigner, k1, 0, &toAddr, big.NewInt(1), t100, f100, txGas, nil)
	if err := lp.Add([]*types.Transaction{txA1}, false, true)[0]; err != nil {
		t.Fatalf("insert txA1: %v", err)
	}

	// Replacement 1: equal price (100 -> 100) refused.
	txA1Eq := signAccountTransfer(lSigner, k1, 0, &toAddr, big.NewInt(2), t100, f100, txGas, nil)
	errRepEq := lp.Add([]*types.Transaction{txA1Eq}, false, true)[0]
	repEqOk := errRepEq == nil
	if !errors.Is(errRepEq, txpool.ErrReplaceUnderpriced) {
		t.Fatalf("equal replacement: err=%v", errRepEq)
	}

	// Replacement 2: +9% bump (100 -> 109) refused.
	t109, f109 := feeAt(109)
	txA1Low := signAccountTransfer(lSigner, k1, 0, &toAddr, big.NewInt(3), t109, f109, txGas, nil)
	errRepLow := lp.Add([]*types.Transaction{txA1Low}, false, true)[0]
	repLowOk := errRepLow == nil
	if !errors.Is(errRepLow, txpool.ErrReplaceUnderpriced) {
		t.Fatalf("9%% replacement: err=%v", errRepLow)
	}

	// Replacement 3: +10% bump (100 -> 110) succeeds, keeping count == 1 and removing old hash.
	t110, f110 := feeAt(110)
	txA1Hi := signAccountTransfer(lSigner, k1, 0, &toAddr, big.NewInt(4), t110, f110, txGas, nil)
	errRepHi := lp.Add([]*types.Transaction{txA1Hi}, false, true)[0]
	repHiOk := errRepHi == nil
	pendAfterRep, _ := lp.Stats()
	oldGoneAfterRep := !lp.Has(txA1.Hash()) && lp.Has(txA1Hi.Hash())
	if !repHiOk || pendAfterRep != 1 || !oldGoneAfterRep {
		t.Fatalf("10%% replacement: err=%v pend=%d oldGone=%v", errRepHi, pendAfterRep, oldGoneAfterRep)
	}

	// Fill remaining slots up to GlobalSlots+GlobalQueue = 5:
	// a1=110 (pending), a2=200 (pending), a3=210 (pending), a4=220 (pending), a5=230 (queued, nonce 1).
	t200, f200 := feeAt(200)
	txA2 := signAccountTransfer(lSigner, k2, 0, &toAddr, big.NewInt(1), t200, f200, txGas, nil)
	t210, f210 := feeAt(210)
	txA3 := signAccountTransfer(lSigner, k3, 0, &toAddr, big.NewInt(1), t210, f210, txGas, nil)
	t220, f220 := feeAt(220)
	txA4 := signAccountTransfer(lSigner, k4, 0, &toAddr, big.NewInt(1), t220, f220, txGas, nil)
	t230, f230 := feeAt(230)
	txA5 := signAccountTransfer(lSigner, k5, 1, &toAddr, big.NewInt(1), t230, f230, txGas, nil)
	for idx, tx := range []*types.Transaction{txA2, txA3, txA4, txA5} {
		if err := lp.Add([]*types.Transaction{tx}, false, true)[0]; err != nil {
			t.Fatalf("fill slot %d: %v", idx+2, err)
		}
	}

	// Underpriced remote tx from a6 at (50 Gwei, 50 Gwei) must be rejected without evicting.
	t50, f50 := feeAt(50)
	txA6Low := signAccountTransfer(lSigner, k6, 0, &toAddr, big.NewInt(1), t50, f50, txGas, nil)
	errUnder := lp.Add([]*types.Transaction{txA6Low}, false, true)[0]
	underRejected := errors.Is(errUnder, txpool.ErrUnderpriced) && !lp.Has(txA6Low.Hash())
	if !underRejected {
		t.Fatalf("underpriced full pool: err=%v", errUnder)
	}

	// Higher-priced remote tx from a7 at (300 Gwei, 300 Gwei) evicts strictly lower-priced a1 (110), keeping higher-priced entries.
	t300, f300 := feeAt(300)
	txA7Hi := signAccountTransfer(lSigner, k7, 0, &toAddr, big.NewInt(1), t300, f300, txGas, nil)
	errEvict := lp.Add([]*types.Transaction{txA7Hi}, false, true)[0]
	evictOk := errEvict == nil
	pendAfterEvict, queuedAfterEvict := lp.Stats()
	lowestEvicted := !lp.Has(txA1Hi.Hash()) && lp.Has(txA2.Hash()) && lp.Has(txA3.Hash()) && lp.Has(txA4.Hash()) && lp.Has(txA5.Hash()) && lp.Has(txA7Hi.Hash())
	if !evictOk || pendAfterEvict+queuedAfterEvict > int(lCfg.GlobalSlots+lCfg.GlobalQueue) || !lowestEvicted {
		t.Fatalf("eviction: err=%v stats=(%d,%d) lowestEvicted=%v", errEvict, pendAfterEvict, queuedAfterEvict, lowestEvicted)
	}

	// Emit PoolRows.lean.
	out := fmt.Sprintf(`-- Generated from live node tests by record_test.go.
-- Do not edit by hand; regenerate via project.py.
import PoolRouting
import MarkerGuard
import ProofAdmission

namespace Ghost.TxPool

def observedMinBindingGas : Nat := %d
def observedMaxBundleCap : Nat := %d

/-- (txType, checkTxType, legacyFilter, ghostFilter, blobFilter, filterType, validateTypeGate) -/
def routingRows : List (Nat × TypeVerdict × Bool × Bool × Bool × Bool × ValidateTypeGate) := [
%s
]

/-- (gasLimit, count, stateOk, verifierAns, verdict, verified, peerCharged, heldAfter) -/
def publicRootRows : List (Nat × Nat × Bool × PublicRootVerifierAnswer × PublicRootVerdict × Bool × Bool × Bool) := [
%s
]

/-- (outcome, verdict, charged, rejected, passed, barredAt31, barredAt32) -/
def proofGateRows : List (PreimageOutcome × ProofGateVerdict × Bool × Bool × Bool × Bool × Bool) := [
%s
]

/-- (txType, hasTo, size, dataLen, verdict, charged) -/
def proofSizeRows : List (Nat × Bool × Nat × Nat × ProofTxSizeVerdict × Bool) := [
%s
]

/-- Live marker anti-squatting, duplicate refusal, and canonical spend observations:
    (badProofBlockedHonest, concurrentBadBlockedHonest, dupRejectedNoLeak,
     loserDroppedOnReset, spentNewRejected, overGasBundleRejectedZeroVerify) -/
def markerLiveFlags : Bool × Bool × Bool × Bool × Bool × Bool :=
  (%t, %t, %t, %t, %t, %t)

/-- Live GhostPool capacity observation: (admittedCount, overflowRejected, trackedBytes) -/
def ghostCapObservation : Nat × Bool × Nat :=
  (%d, %t, %d)

/-- Live LegacyPool replacement rows: (bump, oldPrice, newPrice, accepted, countAfter, oldRemoved) -/
def replaceRows : List (Nat × Nat × Nat × Bool × Nat × Bool) := [
  (10, 100, 100, %t, 1, false),
  (10, 100, 109, %t, 1, false),
  (10, 100, 110, %t, %d, %t)
]

/-- Live LegacyPool eviction observation:
    (underpricedRejected, higherPricedAdmitted, lowestVictimEvicted, totalCountAfter, slotCap) -/
def evictionObservation : Bool × Bool × Bool × Nat × Nat :=
  (%t, %t, %t, %d, %d)

end Ghost.TxPool
`,
		observedMinBindingGas,
		observedMaxBundleCap,
		strings.Join(routingRows, ",\n"),
		strings.Join(publicRootRows, ",\n"),
		strings.Join(proofGateRows, ",\n"),
		strings.Join(proofSizeRows, ",\n"),
		pMk.Has(badRev.Hash()) || !pMk.Has(goodRev.Hash()),
		pMk.Has(slowBad.Hash()) || !pMk.Has(honest11.Hash()),
		errors.Is(errDup, ErrMarkerPending) && countAfterDup == countBeforeDup,
		!loserStillHeld,
		errors.Is(errSpentNew, ghostpriv.ErrRevealMarker),
		bv.roots.Load() == 0 && !pBun.Has(overBundle.Hash()),
		capCount, errors.Is(errOverflow, ErrPoolFull), capBytes,
		repEqOk, repLowOk, repHiOk, pendAfterRep, oldGoneAfterRep,
		underRejected, evictOk, lowestEvicted, pendAfterEvict+queuedAfterEvict, lCfg.GlobalSlots+lCfg.GlobalQueue,
	)

	dest := os.Getenv("GHOST_TXPOOL_ROWS")
	if dest == "" {
		t.Fatal("GHOST_TXPOOL_ROWS not set")
	}
	if err := os.WriteFile(dest, []byte(out), 0600); err != nil {
		t.Fatal(err)
	}
}
