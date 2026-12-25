// Compiled only in a test overlay of the selected node.
// Exercises the transaction type gate, account scheme checks, rescue sunset,
// reveal v1/v2 decoders, signature-verify precompile (0x51), statement
// checker (0x61), and policy factory (0x62).
package vm

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/cloudflare/circl/sign/mldsa/mldsa44"
	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/holiman/uint256"
)

func formatNatList(bs []byte) string {
	parts := make([]string, len(bs))
	for i, b := range bs {
		parts[i] = fmt.Sprintf("%d", b)
	}
	return "[" + strings.Join(parts, ",") + "]"
}

func formatOptNat(v *uint64) string {
	if v == nil {
		return "none"
	}
	return fmt.Sprintf("some %d", *v)
}

func TestTxGateRecord(t *testing.T) {
	// 1. Transaction type gate and decoder / sender checks.
	type txEntry struct {
		typ byte
		tx  *types.Transaction
	}
	txs := []txEntry{
		{types.LegacyTxType, types.NewTx(&types.LegacyTx{})},
		{types.AccessListTxType, types.NewTx(&types.AccessListTx{ChainID: big.NewInt(1)})},
		{types.DynamicFeeTxType, types.NewTx(&types.DynamicFeeTx{ChainID: big.NewInt(1)})},
		{types.BlobTxType, types.NewTx(&types.BlobTx{ChainID: uint256.NewInt(1)})},
		{types.GhostRevealTxType, types.NewTx(&types.GhostRevealTx{})},
		{types.GhostDataRevealTxType, types.NewTx(&types.GhostDataRevealTx{})},
		{types.GhostAccountTxType, types.NewTx(&types.GhostAccountTx{ChainID: big.NewInt(1)})},
		{types.GhostPolicyRevealTxType, types.NewTx(&types.GhostPolicyRevealTx{})},
		{types.GhostPolicyActionTxType, types.NewTx(&types.GhostPolicyActionTx{})},
		{types.GhostBundleTxType, types.NewTx(&types.GhostBundleTx{})},
		{types.GhostPublicRootTxType, types.NewTx(&types.GhostPublicRootTx{})},
		{types.GhostBindingTxType, types.NewTx(&types.GhostBindingTx{ChainID: big.NewInt(1)})},
		{types.GhostDirectRevealTxType, types.NewTx(&types.GhostDirectRevealTx{})},
	}
	var txTypeRows []string
	signer := types.NewGhostAccountSigner(types.NewCancunSigner(big.NewInt(1)), checkerGenesis)
	nonAccountRefused := 0
	for _, e := range txs {
		if e.tx.Type() != e.typ {
			t.Fatalf("tx type mismatch: got %#x want %#x", e.tx.Type(), e.typ)
		}
		err := types.CheckTxType(e.tx)
		admitted := err == nil
		isSecp := errors.Is(err, types.ErrSecp256k1TxType)
		txTypeRows = append(txTypeRows, fmt.Sprintf("  (0x%02x, %t, %t)", e.typ, admitted, isSecp))
		if e.typ != types.GhostAccountTxType {
			if _, serr := types.Sender(signer, e.tx); serr == nil {
				t.Fatalf("unexpected sender for tx type %#x", e.typ)
			}
			nonAccountRefused++
		}
	}
	knownTyped := map[byte]bool{
		0x01: true, 0x02: true, 0x03: true,
		0x50: true, 0x51: true, 0x52: true, 0x53: true, 0x54: true,
		0x55: true, 0x56: true, 0x57: true, 0x58: true,
	}
	typedChecked := 0
	setCodeRefused := false
	for b := 0; b <= 0x7f; b++ {
		var tx types.Transaction
		err := tx.UnmarshalBinary([]byte{byte(b), 0xc0})
		if !knownTyped[byte(b)] {
			if !errors.Is(err, types.ErrTxTypeNotSupported) {
				t.Fatalf("byte %#02x: expected ErrTxTypeNotSupported, got %v", b, err)
			}
			if b == 0x04 {
				setCodeRefused = true
			}
		}
		typedChecked++
	}

	// 2. Account scheme sizes, verify gas, canonical normalization, rescue sunset.
	schemesChecked := 0
	for code := 0; code <= 65535; code++ {
		s := uint16(code)
		_, _, ok := types.GhostSchemeSizes(s)
		vg := ghost.AccountTxVerifyGas(s)
		want := code >= 1 && code <= 4
		if ok != want || (vg > 0) != want {
			t.Fatalf("scheme %#04x: sizes ok=%t, verifyGas=%d, want %t", code, ok, vg, want)
		}
		schemesChecked++
	}
	var schemeRows []string
	for _, s := range []uint16{0, 1, 2, 3, 4, 5, 65535} {
		pk, sig, ok := types.GhostSchemeSizes(s)
		vg := ghost.AccountTxVerifyGas(s)
		canon := types.GhostCanonicalScheme(s)
		schemeRows = append(schemeRows, fmt.Sprintf("  (%d, %t, %d, %d, %d, %d)", s, ok, pk, sig, vg, canon))
	}
	rescuePk := make([]byte, types.GhostRescuePublicKeySize)
	for i := range rescuePk {
		rescuePk[i] = byte((i*31 + 7) & 0xff)
	}
	rescueIdentityMatches :=
		types.GhostAccountAddressOf(types.GhostSchemeMLDSA44Rescue, rescuePk) ==
			types.GhostAccountAddressOf(types.GhostSchemeSLHDSARescue, rescuePk) &&
			types.GhostAccountKeyIdentityOf(types.GhostSchemeMLDSA44Rescue, rescuePk) ==
				types.GhostAccountKeyIdentityOf(types.GhostSchemeSLHDSARescue, rescuePk)

	var sunsetRows []string
	cutoff := uint64(100)
	for _, cfg := range []*uint64{nil, &cutoff} {
		restore := ghost.SetMLRescueHeight(cfg)
		heights := []uint64{0, 99, 100, 101}
		if cfg != nil {
			heights = append(heights, 1000)
		}
		for _, h := range heights {
			for _, s := range []uint16{1, 2, 3, 4} {
				_, _, ok := types.GhostSchemeSizes(s)
				admitted := ok && ghost.AccountTxVerifyGas(s) > 0 &&
					!(s == types.GhostSchemeMLDSA44Rescue && ghost.MLRescueSunset(h))
				sunsetRows = append(sunsetRows, fmt.Sprintf("  (%s, %d, %d, %t)", formatOptNat(cfg), h, s, admitted))
			}
		}
		restore()
	}

	// 0x52 vs 0x57 signing-hash domain separation.
	toAddr := common.HexToAddress("0x000000000000000000000000000000000000beef")
	accTx := types.NewTx(&types.GhostAccountTx{
		ChainID:   big.NewInt(1),
		Nonce:     7,
		GasTipCap: big.NewInt(1),
		GasFeeCap: big.NewInt(2),
		Gas:       50000,
		To:        &toAddr,
		Value:     big.NewInt(10),
		Data:      []byte{0xaa, 0xbb},
		Scheme:    types.GhostScheme(types.GhostSchemeMLDSA44),
		PublicKey: make([]byte, types.GhostMLDSA44PublicKeySize),
		Signature: make([]byte, types.GhostMLDSA44SignatureSize),
	})
	bindTx := types.NewTx(&types.GhostBindingTx{
		ChainID:   big.NewInt(1),
		Nonce:     7,
		GasTipCap: big.NewInt(1),
		GasFeeCap: big.NewInt(2),
		Gas:       50000,
		To:        &toAddr,
		Value:     big.NewInt(10),
		Data:      []byte{0xaa, 0xbb},
		Scheme:    types.GhostScheme(types.GhostSchemeMLDSA44),
		Binding:   types.NewGhostBinding(toAddr, common.Hash{1}, common.Hash{2}),
	})
	h52 := signer.Hash(accTx)
	h57, ok57 := bindTx.GhostBindingTxHash(checkerGenesis)
	sigHashSeparated := ok57 && h52 != h57

	// 0x50 reveal v1 vs v2 decoding and gas.
	type revealCase struct {
		envLen  int
		ver     uint16
		tagZero bool
	}
	var revealRows []string
	for _, rc := range []revealCase{
		{types.GhostRevealV1EnvelopeSize, ghostpriv.RevealVersionV1, true},
		{types.GhostRevealEnvelopeSize, ghostpriv.RevealVersion, false},
		{types.GhostRevealV1EnvelopeSize, ghostpriv.RevealVersion, true},
		{types.GhostRevealEnvelopeSize, ghostpriv.RevealVersionV1, false},
		{types.GhostRevealEnvelopeSize, ghostpriv.RevealVersion, true},
		{types.GhostRevealV1EnvelopeSize + 1, ghostpriv.RevealVersionV1, true},
	} {
		env := make([]byte, rc.envLen)
		env[0] = types.GhostRevealTxType
		if len(env) >= 3 {
			binary.BigEndian.PutUint16(env[1:3], rc.ver)
		}
		if rc.envLen == types.GhostRevealEnvelopeSize && !rc.tagZero {
			env[len(env)-1] = 1
		}
		r, err := ghostpriv.DecodeReveal(env)
		dec := "none"
		var gas uint64
		if err == nil {
			if r.IsV1() {
				dec = "some .v1"
			} else {
				dec = "some .v2"
			}
			tx, txErr := types.NewGhostRevealTx(env)
			if txErr != nil {
				t.Fatalf("NewGhostRevealTx failed after DecodeReveal: %v", txErr)
			}
			gas = tx.Gas()
			if gas != r.Gas() {
				t.Fatalf("reveal gas mismatch: tx=%d decode=%d", gas, r.Gas())
			}
		}
		revealRows = append(revealRows, fmt.Sprintf("  (%d, %d, %t, %s, %d)", rc.envLen, rc.ver, rc.tagZero, dec, gas))
	}

	// 3. Precompile 0x51: signature verify.
	var seed [mldsa44.SeedSize]byte
	for i := range seed {
		seed[i] = byte(i + 1)
	}
	pk44, sk44 := mldsa44.NewKeyFromSeed(&seed)
	pkBytes := pk44.Bytes()
	msg := make([]byte, 32)
	msg[0] = 0x42
	appCtx := []byte("app/sig/v1")
	validSig := make([]byte, mldsa44.SignatureSize)
	if err := mldsa44.SignTo(sk44, msg, appCtx, false, validSig); err != nil {
		t.Fatal(err)
	}
	build51 := func(scheme uint16, ctx, pk, sig, m []byte) []byte {
		out := make([]byte, 0, 3+len(ctx)+len(pk)+len(sig)+len(m))
		out = append(out, byte(scheme>>8), byte(scheme), byte(len(ctx)))
		out = append(out, ctx...)
		out = append(out, pk...)
		out = append(out, sig...)
		out = append(out, m...)
		return out
	}
	sv := &signatureVerify{}
	type svCase struct {
		scheme uint16
		ctx    string
	}
	var sigVerifyRows []string
	for _, c := range []svCase{
		{0x0000, "app/sig/v1"},
		{0x0001, "app/sig/v1"},
		{0x0002, "app/sig/v1"},
		{0x0003, "app/sig/v1"},
		{0x0004, "app/sig/v1"},
		{0x0001, ""},
		{0x0001, "ghost/tx"},
		{0x0001, "ghost/tx/"},
		{0x0001, "ghost/tx/v1"},
		{0x0001, "ghost/tx/extra"},
	} {
		in := build51(c.scheme, []byte(c.ctx), pkBytes, validSig, msg)
		reqGas := sv.RequiredGas(in)
		_, err := parseSignatureVerify(in)
		code := 0
		switch {
		case err == nil:
			code = 0
		case errors.Is(err, ErrSignatureVerifyShort):
			code = 1
		case errors.Is(err, ErrSignatureVerifyScheme):
			code = 2
		case errors.Is(err, ErrSignatureVerifyContext):
			code = 3
		default:
			t.Fatalf("unexpected 0x51 error: %v", err)
		}
		sigVerifyRows = append(sigVerifyRows, fmt.Sprintf("  (%d, %s, %d, %d)", c.scheme, formatNatList([]byte(c.ctx)), code, reqGas))
	}
	// Verify live signature check returns 1 on valid, 0 on tampered, error on ghost/tx/v1.
	env51 := newPolicyEnv(t)
	retOk, _, errOk := env51.evm(2, nil).StaticCall(AccountRef(policySender), SignatureVerifyAddress, build51(0x0001, appCtx, pkBytes, validSig, msg), 100_000)
	badSig := append([]byte(nil), validSig...)
	badSig[0] ^= 1
	retBad, _, errBad := env51.evm(2, nil).StaticCall(AccountRef(policySender), SignatureVerifyAddress, build51(0x0001, appCtx, pkBytes, badSig, msg), 100_000)
	_, _, errTxCtx := env51.evm(2, nil).StaticCall(AccountRef(policySender), SignatureVerifyAddress, build51(0x0001, []byte(types.GhostAccountTxContext), pkBytes, validSig, msg), 100_000)
	sigVerifyLiveValid := errOk == nil && bytes.Equal(retOk, signatureValid) &&
		errBad == nil && bytes.Equal(retBad, signatureInvalid) &&
		errors.Is(errTxCtx, ErrSignatureVerifyContext)

	// 4. Precompile 0x61: statement checker (including panic fail-closed & sticky check).
	useStubVerifier(t)
	env61 := newPolicyEnv(t)
	chainID := checkerChainID(t)
	policyAddr := common.HexToAddress("0x00000000000000000000000000000000c0ffee11")
	validIn := statementInput(t, chainID, checkerGenesis, policyAddr, 7)
	invalidIn := append([]byte(nil), validIn...)
	invalidIn[200] ^= 0x01
	wrongCodeIn := append([]byte{0x05}, validIn[1:]...)
	frozen := frozenFrame(policyAddr)
	const callGas = uint64(1_000_000)

	type cRow struct {
		opLean, verLean string
		val             uint64
		isFrozen        bool
		gas             uint64
		stmtCode        byte
		input           []byte
		verifier        ghostpriv.Verifier
		setVerifier     bool
		run             func(e *EVM, input []byte, gas uint64) ([]byte, uint64, error)
	}
	cCases := []cRow{
		{".staticCall", ".accepted", 0, true, callGas, 0x06, validIn, nil, false,
			func(e *EVM, in []byte, g uint64) ([]byte, uint64, error) {
				return e.StaticCall(frozen, ghost.StatementCheckerAddress, in, g)
			}},
		{".call", ".accepted", 0, true, callGas, 0x06, validIn, nil, false,
			func(e *EVM, in []byte, g uint64) ([]byte, uint64, error) {
				return e.Call(frozen, ghost.StatementCheckerAddress, in, g, new(uint256.Int))
			}},
		{".staticCall", ".rejected", 0, true, callGas, 0x06, invalidIn, nil, false,
			func(e *EVM, in []byte, g uint64) ([]byte, uint64, error) {
				return e.StaticCall(frozen, ghost.StatementCheckerAddress, in, g)
			}},
		{".staticCall", ".accepted", 0, false, callGas, 0x06, validIn, nil, false,
			func(e *EVM, in []byte, g uint64) ([]byte, uint64, error) {
				return e.StaticCall(AccountRef(policyAddr), ghost.StatementCheckerAddress, in, g)
			}},
		{".call", ".accepted", 1, true, callGas, 0x06, validIn, nil, false,
			func(e *EVM, in []byte, g uint64) ([]byte, uint64, error) {
				return e.Call(frozen, ghost.StatementCheckerAddress, in, g, uint256.NewInt(1))
			}},
		{".callCode", ".accepted", 0, true, callGas, 0x06, validIn, nil, false,
			func(e *EVM, in []byte, g uint64) ([]byte, uint64, error) {
				return e.CallCode(frozen, ghost.StatementCheckerAddress, in, g, new(uint256.Int))
			}},
		{".delegateCall", ".accepted", 0, true, callGas, 0x06, validIn, nil, false,
			func(e *EVM, in []byte, g uint64) ([]byte, uint64, error) {
				return e.DelegateCall(frozen, ghost.StatementCheckerAddress, in, g)
			}},
		{".staticCall", ".accepted", 0, true, callGas, 0x05, wrongCodeIn, nil, false,
			func(e *EVM, in []byte, g uint64) ([]byte, uint64, error) {
				return e.StaticCall(frozen, ghost.StatementCheckerAddress, in, g)
			}},
		{".staticCall", ".accepted", 0, true, checkerFullGas - 1, 0x06, validIn, nil, false,
			func(e *EVM, in []byte, g uint64) ([]byte, uint64, error) {
				return e.StaticCall(frozen, ghost.StatementCheckerAddress, in, g)
			}},
		{".staticCall", ".noVerifier", 0, true, callGas, 0x06, validIn, unlinkedVerifier{}, true,
			func(e *EVM, in []byte, g uint64) ([]byte, uint64, error) {
				return e.StaticCall(frozen, ghost.StatementCheckerAddress, in, g)
			}},
		{".staticCall", ".unsupported", 0, true, callGas, 0x06, validIn, preimagelessVerifier{}, true,
			func(e *EVM, in []byte, g uint64) ([]byte, uint64, error) {
				return e.StaticCall(frozen, ghost.StatementCheckerAddress, in, g)
			}},
		{".staticCall", ".verifierPanic", 0, true, callGas, 0x06, validIn, panickingVerifier{err: ghostpriv.ErrVerifierPanic}, true,
			func(e *EVM, in []byte, g uint64) ([]byte, uint64, error) {
				return e.StaticCall(frozen, ghost.StatementCheckerAddress, in, g)
			}},
		{".staticCall", ".verifierPanic", 0, true, callGas, 0x06, validIn, panickingVerifier{err: errors.New("proof rejected: verifier panicked")}, true,
			func(e *EVM, in []byte, g uint64) ([]byte, uint64, error) {
				return e.StaticCall(frozen, ghost.StatementCheckerAddress, in, g)
			}},
	}
	var checkerRows []string
	balancesPreserved := true
	for _, cc := range cCases {
		var restore func()
		if cc.setVerifier {
			restore = ghostpriv.SetVerifier(cc.verifier)
		}
		evm := env61.checkerEVM(2, checkerGenesis).EVM
		balPolicyBefore := env61.state.GetBalance(policyAddr).Clone()
		balSenderBefore := env61.state.GetBalance(policySender).Clone()
		ret, left, err := cc.run(evm, cc.input, cc.gas)
		unv := evm.TakeUnverifiable() != nil
		if !env61.state.GetBalance(policyAddr).Eq(balPolicyBefore) ||
			!env61.state.GetBalance(policySender).Eq(balSenderBefore) {
			balancesPreserved = false
		}
		if restore != nil {
			restore()
		}
		outcomeLean := ".ok"
		switch {
		case err == nil:
			outcomeLean = ".ok"
		case errors.Is(err, ErrOutOfGas):
			outcomeLean = ".outOfGas"
		case errors.Is(err, ErrExecutionReverted):
			outcomeLean = ".reverted"
		default:
			t.Fatalf("unexpected checker error: %v", err)
		}
		retLean := "none"
		if len(ret) == 32 {
			retLean = fmt.Sprintf("some %d", new(big.Int).SetBytes(ret).Uint64())
		} else if len(ret) != 0 {
			t.Fatalf("unexpected checker return length %d", len(ret))
		}
		checkerRows = append(checkerRows, fmt.Sprintf(
			"  (⟨%s, %d, %t, 1, 1, %d, %d, %d, %s⟩, %s, %d, %s, %t)",
			cc.opLean, cc.val, cc.isFrozen, len(cc.input), cc.stmtCode, cc.gas, cc.verLean,
			retLean, left, outcomeLean, unv))
	}
	// Sticky check through a policy catching a panicking 0x61 call.
	stickyPolicy := env61.mustCreatePolicy(1, saltOf(700), checkerPolicyCode(STATICCALL))
	stickyIn := statementInput(t, chainID, checkerGenesis, stickyPolicy, 12)
	restorePanic := ghostpriv.SetVerifier(panickingVerifier{err: ghostpriv.ErrVerifierPanic})
	stickyEVM := env61.checkerEVM(2, checkerGenesis)
	stickyRet, _, stickyErr := stickyEVM.Call(AccountRef(policySender), stickyPolicy, stickyIn, policyTestGas, new(uint256.Int))
	stickyCaught := stickyErr == nil && len(stickyRet) == 96 &&
		new(big.Int).SetBytes(stickyRet[:32]).Sign() == 0 &&
		errors.Is(stickyEVM.TakeUnverifiable(), ErrStatementUnverifiable)
	restorePanic()

	// 5. Native 0x62: policy factory and reserved addresses.
	cleanInit := deployCode(nil, returnOneCode)
	ctorCallInit := deployCode(cat(zeros(7), []byte{byte(CALL), byte(POP)}), returnOneCode)
	ctorStaticInit := deployCode(cat(zeros(6), []byte{byte(STATICCALL), byte(POP)}), returnOneCode)
	ctorCreateInit := deployCode(cat(zeros(3), []byte{byte(CREATE), byte(POP)}), returnOneCode)

	type fCase struct {
		salt     common.Hash
		initCode []byte
		opLean   string
		val      uint64
		readOnly bool
		shortIn  bool
		ctorOps  string
		dup      bool
		run      func(e *policyEnv, in []byte) error
	}
	var factoryRows []string
	fCases := []fCase{
		{saltOf(801), cleanInit, ".call", 0, false, false, "[]", false,
			func(e *policyEnv, in []byte) error {
				_, _, err := e.evm(2, nil).Call(AccountRef(policySender), ghost.PolicyFactoryAddress, in, policyTestGas, new(uint256.Int))
				return err
			}},
		{saltOf(802), cleanInit, ".call", 1, false, false, "[]", false,
			func(e *policyEnv, in []byte) error {
				_, _, err := e.evm(2, nil).Call(AccountRef(policySender), ghost.PolicyFactoryAddress, in, policyTestGas, uint256.NewInt(1))
				return err
			}},
		{saltOf(803), cleanInit, ".staticCall", 0, false, false, "[]", false,
			func(e *policyEnv, in []byte) error {
				_, _, err := e.evm(2, nil).StaticCall(AccountRef(policySender), ghost.PolicyFactoryAddress, in, policyTestGas)
				return err
			}},
		{saltOf(804), cleanInit, ".callCode", 0, false, false, "[]", false,
			func(e *policyEnv, in []byte) error {
				_, _, err := e.evm(2, nil).CallCode(AccountRef(policySender), ghost.PolicyFactoryAddress, in, policyTestGas, new(uint256.Int))
				return err
			}},
		{saltOf(805), cleanInit, ".delegateCall", 0, false, false, "[]", false,
			func(e *policyEnv, in []byte) error {
				_, _, err := e.evm(2, nil).DelegateCall(AccountRef(policySender), ghost.PolicyFactoryAddress, in, policyTestGas)
				return err
			}},
		{saltOf(806), cleanInit, ".call", 0, true, false, "[]", false,
			func(e *policyEnv, in []byte) error {
				// Enter readOnly frame via StaticCall to a caller contract that CALLs 0x62.
				caller := common.HexToAddress("0x00000000000000000000000000000000c0ffee77")
				e.setContract(caller, cat(
					[]byte{byte(CALLDATASIZE), byte(PUSH1), 0, byte(PUSH1), 0, byte(CALLDATACOPY)},
					[]byte{byte(PUSH1), 32, byte(PUSH1), 0, byte(CALLDATASIZE), byte(PUSH1), 0, byte(PUSH1), 0},
					pushAddr(ghost.PolicyFactoryAddress),
					[]byte{byte(GAS), byte(CALL), byte(ISZERO), byte(PUSH1), 0x30, byte(JUMPI), byte(STOP), byte(JUMPDEST)},
					[]byte{byte(PUSH1), 0, byte(PUSH1), 0, byte(REVERT)},
				))
				tr := new(frozenTracer)
				_, _, err := e.evm(2, tr).StaticCall(AccountRef(policySender), caller, in, policyTestGas)
				if tr.hasFault(ErrWriteProtection) || err != nil {
					return ErrWriteProtection
				}
				return nil
			}},
		{saltOf(807), nil, ".call", 0, false, true, "[]", false,
			func(e *policyEnv, in []byte) error {
				_, _, err := e.evm(2, nil).Call(AccountRef(policySender), ghost.PolicyFactoryAddress, in[:16], policyTestGas, new(uint256.Int))
				return err
			}},
		{saltOf(808), ctorCallInit, ".call", 0, false, false, "[codeCALL]", false,
			func(e *policyEnv, in []byte) error {
				_, _, err := e.evm(2, nil).Call(AccountRef(policySender), ghost.PolicyFactoryAddress, in, policyTestGas, new(uint256.Int))
				return err
			}},
		{saltOf(809), ctorStaticInit, ".call", 0, false, false, "[codeSTATICCALL]", false,
			func(e *policyEnv, in []byte) error {
				_, _, err := e.evm(2, nil).Call(AccountRef(policySender), ghost.PolicyFactoryAddress, in, policyTestGas, new(uint256.Int))
				return err
			}},
		{saltOf(810), ctorCreateInit, ".call", 0, false, false, "[codeCREATE]", false,
			func(e *policyEnv, in []byte) error {
				_, _, err := e.evm(2, nil).Call(AccountRef(policySender), ghost.PolicyFactoryAddress, in, policyTestGas, new(uint256.Int))
				return err
			}},
		{saltOf(811), cleanInit, ".call", 0, false, false, "[]", true,
			func(e *policyEnv, in []byte) error {
				if _, _, err := e.evm(2, nil).Call(AccountRef(policySender), ghost.PolicyFactoryAddress, in, policyTestGas, new(uint256.Int)); err != nil {
					t.Fatalf("first creation failed: %v", err)
				}
				_, _, err := e.evm(2, nil).Call(AccountRef(policySender), ghost.PolicyFactoryAddress, in, policyTestGas, new(uint256.Int))
				return err
			}},
	}
	for idx, fc := range fCases {
		envF := newPolicyEnv(t)
		in := factoryInput(fc.salt, fc.initCode)
		inLen := len(in)
		if fc.shortIn {
			inLen = 16
		}
		target := ghost.PolicyAddress(fc.salt, (&codeAndHash{code: fc.initCode}).Hash())
		err := fc.run(envF, in)
		registered := ghost.IsRegisteredPolicy(envF.state, target)
		if fc.dup {
			// Second call must fail without newly registering (it was already registered by the first call).
			registered = err == nil
		}
		outcomeLean := ".ok"
		var fe *ErrFrozenOpcode
		switch {
		case err == nil:
			outcomeLean = ".ok"
		case errors.Is(err, ErrPolicyFactoryCall):
			outcomeLean = ".errFactoryCall"
		case errors.Is(err, ErrPolicyFactoryValue):
			outcomeLean = ".errFactoryValue"
		case errors.Is(err, ErrWriteProtection):
			outcomeLean = ".errWriteProtection"
		case errors.Is(err, ErrPolicyFactoryInput):
			outcomeLean = ".errShortInput"
		case errors.Is(err, ErrContractAddressCollision):
			outcomeLean = ".errCollision"
		case errors.As(err, &fe):
			outcomeLean = ".errFrozenOpcode"
		default:
			t.Fatalf("factory case %d unexpected error: %v", idx, err)
		}
		addrNat := new(big.Int).SetBytes(target.Bytes())
		factoryRows = append(factoryRows, fmt.Sprintf(
			"  (⟨%s, %d, %t, %d, true, 0x%x, %t, %s, false, true, true⟩, %s, %t)",
			fc.opLean, fc.val, fc.readOnly, inLen, addrNat, fc.dup, fc.ctorOps, outcomeLean, registered))
	}

	// Reserved address checks.
	reservedAddrs := []common.Address{
		common.BytesToAddress([]byte{0x00}),
		SignatureVerifyAddress,
		ghost.EscrowNativeAddress,
		ghost.StatementCheckerAddress,
		ghost.PolicyFactoryAddress,
		common.HexToAddress("0x000000000000000000000000000000000000ffff"),
		common.HexToAddress("0x0000000000000000000000000000000000010000"),
		ghost.PolicyRegistryAccount,
		ghost.EscrowAccount,
		ghost.ActionCallerAddress,
		ghost.CommitEntryAddress,
		types.GhostKeyRegistryAccount,
		common.HexToAddress("0x00000000000000000000000000000000c0ffee01"),
	}
	var reservedRows []string
	for _, a := range reservedAddrs {
		n := new(big.Int).SetBytes(a.Bytes())
		reservedRows = append(reservedRows, fmt.Sprintf("  (0x%x, %t)", n, ghost.IsReservedAddress(a)))
	}

	text := fmt.Sprintf(`-- Generated from live node executions by record_test.go.
import TypeGate
import Schemes
import Precompiles

namespace Ghost.TxGate

def observedTxTypes : List (Nat × Bool × Bool) := [
%s
]

def observedTypedBytesChecked : Nat := %d
def observedSetCodeDecodeRefused : Bool := %t
def observedNonAccountSendersRefused : Nat := %d

def observedSchemesChecked : Nat := %d
def observedSchemes : List (Nat × Bool × Nat × Nat × Nat × Nat) := [
%s
]
def observedRescueIdentityMatches : Bool := %t

def observedSunset : List (Option Nat × Nat × Nat × Bool) := [
%s
]

def observedSigHashSeparated : Bool := %t

def observedReveals : List (Nat × Nat × Bool × Option RevealLayout × Nat) := [
%s
]

def observedSigVerify : List (Nat × List Nat × Nat × Nat) := [
%s
]
def observedSigVerifyLiveValid : Bool := %t

def observedChecker : List (CheckerRequest × Option Nat × Nat × CheckerOutcome × Bool) := [
%s
]
def observedCheckerBalancesPreserved : Bool := %t
def observedCheckerSticky : Bool := %t

def observedFactory : List (FactoryRequest × FactoryOutcome × Bool) := [
%s
]

def observedReserved : List (Nat × Bool) := [
%s
]

end Ghost.TxGate
`,
		strings.Join(txTypeRows, ",\n"),
		typedChecked, setCodeRefused, nonAccountRefused,
		schemesChecked, strings.Join(schemeRows, ",\n"), rescueIdentityMatches,
		strings.Join(sunsetRows, ",\n"),
		sigHashSeparated,
		strings.Join(revealRows, ",\n"),
		strings.Join(sigVerifyRows, ",\n"), sigVerifyLiveValid,
		strings.Join(checkerRows, ",\n"), balancesPreserved, stickyCaught,
		strings.Join(factoryRows, ",\n"),
		strings.Join(reservedRows, ",\n"),
	)
	if err := os.WriteFile(os.Getenv("GHOST_TXGATE_RECORD"), []byte(text), 0600); err != nil {
		t.Fatal(err)
	}
}
