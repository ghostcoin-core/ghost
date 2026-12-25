// Compiled only as a test overlay in the selected node.
package ghostpriv_test

import (
	"errors"
	"fmt"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/holiman/uint256"
)

type synthPreimageVerifier struct {
	supported bool
	err       error
	called    int
}

func (v *synthPreimageVerifier) VerifiesPreimage() bool { return v.supported }

func (v *synthPreimageVerifier) VerifyReveal(*ghostpriv.VerifyInputs, []byte) error {
	v.called++
	return v.err
}

type plainNoPreimageVerifier struct {
	called int
}

func (v *plainNoPreimageVerifier) VerifyReveal(*ghostpriv.VerifyInputs, []byte) error {
	v.called++
	return nil
}

// classifyPreimageErr maps a VerifyPreimage return value into the discrete
// outcome tag checked by the Lean status-safety model:
// 0 = accepted, 1 = errInput, 2 = errDomain, 3 = errNoVerifier,
// 4 = errUnsupported, 5 = errVerifierPanic, 6 = errPreimageProof.
func classifyPreimageErr(err error) int {
	switch {
	case err == nil:
		return 0
	case errors.Is(err, ghostpriv.ErrPreimageInput):
		return 1
	case errors.Is(err, ghostpriv.ErrPreimageDomain):
		return 2
	case errors.Is(err, ghostpriv.ErrNoVerifier):
		return 3
	case errors.Is(err, ghostpriv.ErrStatementUnsupported):
		return 4
	case errors.Is(err, ghostpriv.ErrVerifierPanic):
		return 5
	case errors.Is(err, ghostpriv.ErrPreimageProof):
		return 6
	default:
		return 99
	}
}

func TestFfiBoundsRecord(t *testing.T) {
	restore := ghostpriv.SetVerifier(nil)
	defer restore()

	// 1. Export Go envelope, proof-field, and root-framing constants.
	sizePairs := [][2]int{
		{1, ghostpriv.ProofSize},
		{2, ghostpriv.ActionProofSize},
		{3, ghostpriv.EnvelopeSize},
		{4, ghostpriv.PayloadSize},
		{5, ghostpriv.EnvelopeSizeV1},
		{6, ghostpriv.PayloadSizeV1},
		{7, types.GhostDataRevealEnvelopeSize},
		{8, types.GhostPolicyRevealEnvelopeSize},
		{9, types.GhostPolicyActionEnvelopeSize},
		{10, ghostpriv.PreimageInputSize},
		{11, ghostpriv.RootKeySize},
		{12, ghostpriv.RootBindingSize},
		{13, ghostpriv.BundleRevealPublicSize},
		{14, ghostpriv.PublicBindingSize},
	}
	var sizeRows []string
	for _, pair := range sizePairs {
		sizeRows = append(sizeRows, fmt.Sprintf("  (%d, %d)", pair[0], pair[1]))
	}

	// 2. Exercise the unlinked/nocgo DefaultVerifier fail-closed matrix.
	if ghostpriv.CanVerifyProofs() {
		t.Fatal("expected unlinked nocgo build in overlay run")
	}
	def := ghostpriv.DefaultVerifier()
	canProofs := ghostpriv.CanVerifyProofs()
	canRoots := ghostpriv.CanVerifyRootProofs()
	if canProofs || canRoots {
		t.Fatalf("nocgo capabilities: proofs=%v roots=%v", canProofs, canRoots)
	}
	sampleProof := make([]byte, 64)
	nocgoChecks := []struct {
		id     int
		closed bool
	}{
		{1, errors.Is(def.VerifyReveal(&ghostpriv.VerifyInputs{Kind: ghosttree.Coin, Purpose: ghostpriv.PurposeReveal, Version: ghostpriv.RevealVersionV1}, sampleProof), ghostpriv.ErrNoVerifier)},
		{2, errors.Is(def.VerifyReveal(&ghostpriv.VerifyInputs{Kind: ghosttree.Coin, Purpose: ghostpriv.PurposeReveal, Version: ghostpriv.RevealVersion}, sampleProof), ghostpriv.ErrNoVerifier)},
		{3, errors.Is(def.VerifyReveal(&ghostpriv.VerifyInputs{Kind: ghosttree.Coin, Purpose: ghostpriv.PurposePolicySpend, Version: ghostpriv.PolicyRevealVersion}, sampleProof), ghostpriv.ErrNoVerifier)},
		{4, errors.Is(def.VerifyReveal(&ghostpriv.VerifyInputs{Kind: ghosttree.Coin, Purpose: ghostpriv.PurposeAction, Version: ghostpriv.PolicyActionVersion}, sampleProof), ghostpriv.ErrNoVerifier)},
		{5, errors.Is(def.VerifyReveal(&ghostpriv.VerifyInputs{Kind: ghosttree.Coin, Purpose: ghostpriv.PurposePreimage, Version: ghostpriv.PreimageVersion}, sampleProof), ghostpriv.ErrNoVerifier)},
		{6, errors.Is(def.VerifyReveal(&ghostpriv.VerifyInputs{Kind: ghosttree.Data, Purpose: ghostpriv.PurposeReveal, Version: ghostpriv.Version}, sampleProof), ghostpriv.ErrNoVerifier)},
		{7, errors.Is(def.VerifyReveal(&ghostpriv.VerifyInputs{Kind: ghosttree.Data, Purpose: ghostpriv.PurposeRevoke, Version: ghostpriv.Version}, sampleProof), ghostpriv.ErrNoVerifier)},
		{8, errors.Is(def.VerifyReveal(nil, nil), ghostpriv.ErrNoVerifier)},
		{9, errors.Is(ghostpriv.VerifyHold(&ghostpriv.HoldInputs{ChainID: 1}, sampleProof), ghostpriv.ErrNoVerifier)},
		{10, errors.Is(ghostpriv.VerifyHold(nil, nil), ghostpriv.ErrNoVerifier)},
		{11, errors.Is(ghostpriv.VerifyBundleRoot(nil, &ghostpriv.BundleInputs{ChainID: 1, RevealVersion: ghostpriv.RevealVersion, Count: 1}, make([]byte, ghostpriv.ProofSize)), ghostpriv.ErrBundleUnsupported)},
		{12, errors.Is(ghostpriv.VerifyPublicRoot(nil, &ghostpriv.PublicRootInputs{ChainID: 1, Version: ghostpriv.PublicRootVersion, Count: 1}, make([]byte, ghostpriv.ProofSize)), ghostpriv.ErrPublicRootUnsupported)},
		{13, !canProofs && !canRoots},
	}
	var nocgoRows []string
	for _, c := range nocgoChecks {
		if !c.closed {
			t.Fatalf("nocgo check %d did not fail closed", c.id)
		}
		nocgoRows = append(nocgoRows, fmt.Sprintf("  (%d, %t)", c.id, c.closed))
	}

	// 3. Exercise VerifyPreimage across every input, domain, support, panic, and rejection branch.
	validPre := &ghostpriv.Preimage{
		Y:     ghostpriv.PreimageY(common.HexToHash("0x1234")),
		Proof: make([]byte, 32),
	}
	validInput, err := validPre.MarshalBinary()
	if err != nil {
		t.Fatal(err)
	}
	badStmtInput := append([]byte{0x05}, validInput[1:]...)
	shortInput := validInput[:len(validInput)-1]
	longInput := append(append([]byte{}, validInput...), 0)
	chainID := uint64(6777972)
	genesis := common.HexToHash("0x01")
	policy := common.HexToAddress("0x02")

	// VerifyPreimage vRes tags:
	// 0 = ok, 1 = errNoVerifier, 2 = errStatementUnsupported,
	// 3 = errVerifierPanic, 4 = cgo panic string ("verifier panicked"),
	// 5 = cgo rejected, 6 = cgo malformed input, 7 = cgo bad argument,
	// 8 = cgo unknown status 99.
	type preCase struct {
		id        int
		inputOk   bool
		domainOk  bool
		supported bool
		vTag      int
		run       func() error
	}
	plainV := &plainNoPreimageVerifier{}
	falsePreV := &synthPreimageVerifier{supported: false, err: nil}
	preCases := []preCase{
		{1, true, true, true, 0, func() error {
			return ghostpriv.VerifyPreimage(&synthPreimageVerifier{supported: true, err: nil}, chainID, genesis, policy, validInput)
		}},
		{2, false, true, true, 0, func() error {
			return ghostpriv.VerifyPreimage(&synthPreimageVerifier{supported: true, err: nil}, chainID, genesis, policy, shortInput)
		}},
		{3, false, true, true, 0, func() error {
			return ghostpriv.VerifyPreimage(&synthPreimageVerifier{supported: true, err: nil}, chainID, genesis, policy, longInput)
		}},
		{4, false, true, true, 0, func() error {
			return ghostpriv.VerifyPreimage(&synthPreimageVerifier{supported: true, err: nil}, chainID, genesis, policy, badStmtInput)
		}},
		{5, true, false, true, 0, func() error {
			return ghostpriv.VerifyPreimage(&synthPreimageVerifier{supported: true, err: nil}, 0, genesis, policy, validInput)
		}},
		{6, true, false, true, 0, func() error {
			return ghostpriv.VerifyPreimage(&synthPreimageVerifier{supported: true, err: nil}, chainID, common.Hash{}, policy, validInput)
		}},
		{7, true, true, false, 0, func() error {
			return ghostpriv.VerifyPreimage(plainV, chainID, genesis, policy, validInput)
		}},
		{8, true, true, false, 0, func() error {
			return ghostpriv.VerifyPreimage(falsePreV, chainID, genesis, policy, validInput)
		}},
		{9, true, true, false, 1, func() error {
			return ghostpriv.VerifyPreimage(nil, chainID, genesis, policy, validInput)
		}},
		{10, true, true, true, 1, func() error {
			return ghostpriv.VerifyPreimage(&synthPreimageVerifier{supported: true, err: ghostpriv.ErrNoVerifier}, chainID, genesis, policy, validInput)
		}},
		{11, true, true, true, 2, func() error {
			return ghostpriv.VerifyPreimage(&synthPreimageVerifier{supported: true, err: ghostpriv.ErrStatementUnsupported}, chainID, genesis, policy, validInput)
		}},
		{12, true, true, true, 3, func() error {
			return ghostpriv.VerifyPreimage(&synthPreimageVerifier{supported: true, err: ghostpriv.ErrVerifierPanic}, chainID, genesis, policy, validInput)
		}},
		{13, true, true, true, 4, func() error {
			return ghostpriv.VerifyPreimage(&synthPreimageVerifier{supported: true, err: fmt.Errorf("reveal proof not accepted: verifier panicked")}, chainID, genesis, policy, validInput)
		}},
		{14, true, true, true, 5, func() error {
			return ghostpriv.VerifyPreimage(&synthPreimageVerifier{supported: true, err: fmt.Errorf("reveal proof not accepted: rejected")}, chainID, genesis, policy, validInput)
		}},
		{15, true, true, true, 6, func() error {
			return ghostpriv.VerifyPreimage(&synthPreimageVerifier{supported: true, err: fmt.Errorf("reveal proof not accepted: malformed input")}, chainID, genesis, policy, validInput)
		}},
		{16, true, true, true, 7, func() error {
			return ghostpriv.VerifyPreimage(&synthPreimageVerifier{supported: true, err: fmt.Errorf("reveal proof not accepted: bad argument")}, chainID, genesis, policy, validInput)
		}},
		{17, true, true, true, 8, func() error {
			return ghostpriv.VerifyPreimage(&synthPreimageVerifier{supported: true, err: fmt.Errorf("reveal proof not accepted: unknown status 99")}, chainID, genesis, policy, validInput)
		}},
	}
	var preRows []string
	for _, c := range preCases {
		err := c.run()
		cls := classifyPreimageErr(err)
		if cls == 99 {
			t.Fatalf("preimage case %d: unexpected error %v", c.id, err)
		}
		preRows = append(preRows, fmt.Sprintf("  (%d, %t, %t, %t, %d, %d)", c.id, c.inputOk, c.domainOk, c.supported, c.vTag, cls))
	}
	if plainV.called != 0 || falsePreV.called != 0 {
		t.Fatalf("unsupported verifier was invoked: plain=%d false=%d", plainV.called, falsePreV.called)
	}

	// 4. Exercise live envelope length guards on short-by-1, exact, and long-by-1 inputs.
	rev := &ghostpriv.Reveal{
		Version:      ghostpriv.RevealVersion,
		ChainID:      chainID,
		Out:          uint256.NewInt(1),
		Fee:          uint256.NewInt(1),
		RemainderTag: [16]byte{1},
	}
	revV2Bytes, err := rev.MarshalBinary()
	if err != nil {
		t.Fatal(err)
	}
	revV1 := &ghostpriv.Reveal{
		Version: ghostpriv.RevealVersionV1,
		ChainID: chainID,
		Out:     uint256.NewInt(1),
		Fee:     uint256.NewInt(1),
	}
	revV1Bytes, err := revV1.MarshalBinary()
	if err != nil {
		t.Fatal(err)
	}
	polRev := &ghostpriv.PolicyReveal{
		Version: ghostpriv.PolicyRevealVersion,
		ChainID: chainID,
		Out:     uint256.NewInt(1),
		Fee:     uint256.NewInt(1),
	}
	polBytes, err := polRev.MarshalBinary()
	if err != nil {
		t.Fatal(err)
	}
	act := &ghostpriv.Action{
		Version:           ghostpriv.PolicyActionVersion,
		ChainID:           chainID,
		ExpectedRemaining: uint256.NewInt(2),
		Debit:             uint256.NewInt(1),
	}
	actBytes, err := act.MarshalBinary()
	if err != nil {
		t.Fatal(err)
	}
	dataRev := &ghostpriv.DataReveal{
		Version: ghostpriv.Version,
		ChainID: chainID,
		Purpose: ghostpriv.PurposeField(ghostpriv.PurposeReveal),
		Out:     new(uint256.Int),
		Fee:     uint256.NewInt(1),
	}
	dataBytes, err := dataRev.MarshalBinary()
	if err != nil {
		t.Fatal(err)
	}
	bun := &ghostpriv.Bundle{
		Version: ghostpriv.BundleVersion,
		ChainID: chainID,
		Reveals: []*ghostpriv.Reveal{rev},
	}
	bunBytes, err := bun.MarshalBinary()
	if err != nil {
		t.Fatal(err)
	}
	pub := &ghostpriv.PublicRoot{
		Version:  ghostpriv.PublicRootVersion,
		ChainID:  chainID,
		Bindings: []types.GhostBinding{{0x05}},
	}
	pubBytes, err := pub.MarshalBinary()
	if err != nil {
		t.Fatal(err)
	}

	// Envelope kind ids: 1=coinV2, 2=coinV1, 3=policyReveal, 4=policyAction,
	// 5=preimageInput, 6=dataReveal, 7=bundle(count=1), 8=publicRoot(count=1).
	type envTest struct {
		kind int
		raw  []byte
		dec  func([]byte) error
	}
	envTests := []envTest{
		{1, revV2Bytes, func(b []byte) error { _, e := ghostpriv.DecodeReveal(b); return e }},
		{2, revV1Bytes, func(b []byte) error { _, e := ghostpriv.DecodeReveal(b); return e }},
		{3, polBytes, func(b []byte) error { _, e := ghostpriv.DecodePolicyReveal(b); return e }},
		{4, actBytes, func(b []byte) error { _, e := ghostpriv.DecodeAction(b); return e }},
		{5, validInput, func(b []byte) error { _, e := ghostpriv.DecodePreimageInput(b); return e }},
		{6, dataBytes, func(b []byte) error { _, e := ghostpriv.DecodeDataReveal(b); return e }},
		{7, bunBytes, func(b []byte) error { _, e := ghostpriv.DecodeBundle(b); return e }},
		{8, pubBytes, func(b []byte) error { _, e := ghostpriv.DecodePublicRoot(b); return e }},
	}
	var envRows []string
	for _, et := range envTests {
		short := et.raw[:len(et.raw)-1]
		long := append(append([]byte{}, et.raw...), 0)
		for _, sample := range [][]byte{short, et.raw, long} {
			ok := et.dec(sample) == nil
			envRows = append(envRows, fmt.Sprintf("  (%d, %d, %t)", et.kind, len(sample), ok))
		}
	}

	out := fmt.Sprintf(`-- Generated from the pinned node's ghostpriv package tests.
namespace Ghost.FfiBounds

def goObservedSizes : List (Nat × Nat) := [
%s]

def nocgoRows : List (Nat × Bool) := [
%s]

def preimageRows : List (Nat × Bool × Bool × Bool × Nat × Nat) := [
%s]

def envelopeRows : List (Nat × Nat × Bool) := [
%s]

end Ghost.FfiBounds
`, strings.Join(sizeRows, ",\n"), strings.Join(nocgoRows, ",\n"), strings.Join(preRows, ",\n"), strings.Join(envRows, ",\n"))

	if err := os.WriteFile(os.Getenv("GHOST_FFIBOUNDS_ROWS"), []byte(out), 0600); err != nil {
		t.Fatal(err)
	}
}
