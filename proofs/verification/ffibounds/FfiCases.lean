import DecodeBounds
import StatusSafety
import ReleaseGate
import FfiRows

namespace Ghost.FfiBounds

/-- Expected Go size table aligned by row ID with `FfiRows.goObservedSizes`. -/
def expectedGoSize : Nat → Nat
  | 1 => proofFieldBytes
  | 2 => actionProofBytes
  | 3 => revealV2EnvelopeBytes
  | 4 => revealV2PayloadBytes
  | 5 => revealV1EnvelopeBytes
  | 6 => revealV1PayloadBytes
  | 7 => dataRevealEnvelopeBytes
  | 8 => policyRevealEnvelopeBytes
  | 9 => actionEnvelopeBytes
  | 10 => preimageInputBytes
  | 11 => rootKeyBytes
  | 12 => rootBindingBytes
  | 13 => revealPublicBytes
  | 14 => publicTxBytes
  | _ => 0

def preimageVTagToResult : Nat → GoVerifyResult
  | 0 => .ok
  | 1 => .errNoVerifier
  | 2 => .errStatementUnsupported
  | 3 => .errVerifierPanic
  | 4 => goCgoVerify true true true (statusPanicked : Int)
  | 5 => goCgoVerify true true true (statusRejected : Int)
  | 6 => goCgoVerify true true true (statusMalformedInput : Int)
  | 7 => goCgoVerify true true true (statusBadArgument : Int)
  | 8 => goCgoVerify true true true 99
  | _ => .errProofStatement

def preimageResultCode : PreimageResult → Nat
  | .accepted => 0
  | .errInput => 1
  | .errDomain => 2
  | .errNoVerifier => 3
  | .errUnsupported => 4
  | .errVerifierPanic => 5
  | .errPreimageProof => 6

def checkGoSizeRow (r : Nat × Nat) : Bool :=
  expectedGoSize r.1 == r.2

def checkPreimageRow (r : Nat × Bool × Bool × Bool × Nat × Nat) : Bool :=
  let (_, inOk, domOk, sup, vTag, obsCode) := r
  preimageResultCode (verifyPreimage inOk domOk sup (preimageVTagToResult vTag)) == obsCode

def checkEnvelopeRow (r : Nat × Nat × Bool) : Bool :=
  let (kind, len, obsOk) := r
  decide (len = envelopeExpectedLen kind) == obsOk

theorem goSizesAgree :
    goObservedSizes.all checkGoSizeRow = true ∧ goObservedSizes.length = 14 := by
  decide +kernel

theorem nocgoObservationsHold :
    nocgoRows.all (fun r => r.2) = true ∧ nocgoRows.length = 13 := by
  decide +kernel

theorem preimageObservationsMatch :
    preimageRows.all checkPreimageRow = true ∧ preimageRows.length = 17 := by
  decide +kernel

theorem envelopeObservationsMatch :
    envelopeRows.all checkEnvelopeRow = true ∧ envelopeRows.length = 24 := by
  decide +kernel

/-- Concrete pinned production key candidates extracted from `proofs/keys/*.{hex,sha256}`
    and `verifier_cgo_productionroot.go`. -/
def validBundleKeyCandidate : KeyCandidate :=
  ⟨true, bundleKeyLen, bundleKeyPathWord, bundleKeyDigest, bundleKeyDigest,
   true, bundleKeyDigest, false⟩

def validPublicKeyCandidate : KeyCandidate :=
  ⟨true, publicKeyLen, publicKeyPathWord, publicKeyDigest, publicKeyDigest,
   true, publicKeyDigest, false⟩

def releaseLinuxFlags : BuildFlags := ⟨true, true, false, false, true⟩
def ghostproofsLinuxFlags : BuildFlags := ⟨true, false, true, false, true⟩
def nocgoLinuxFlags : BuildFlags := ⟨false, false, false, false, true⟩
def releaseTest14Flags : BuildFlags := ⟨true, true, false, true, true⟩
def releaseNocgoLinuxFlags : BuildFlags := ⟨false, true, false, false, true⟩

theorem pinnedProductionKeysAccepted :
    loadProductionRootKeyOk .bundle validBundleKeyCandidate = true ∧
    loadProductionRootKeyOk .publicRoot validPublicKeyCandidate = true ∧
    loadProductionRootKeyOk .bundle validPublicKeyCandidate = false ∧
    loadProductionRootKeyOk .publicRoot validBundleKeyCandidate = false ∧
    publicNetworkStartupOk releaseLinuxFlags
      (loadProductionRootKeyOk .bundle validBundleKeyCandidate)
      (loadProductionRootKeyOk .publicRoot validPublicKeyCandidate) = true ∧
    publicNetworkStartupOk ghostproofsLinuxFlags true true = false ∧
    publicNetworkStartupOk nocgoLinuxFlags true true = false ∧
    compiles releaseTest14Flags = false ∧
    compiles releaseNocgoLinuxFlags = false := by
  decide +kernel

/-- Concrete structural DoS cases matching `proofs/src/bounded.rs` unit tests:
    100,000-empty-Vec flood, 20,000-element sequence over `max_seq_len`,
    overlong varint `[0x80, 0x00]`, and non-zero trailing byte. -/
theorem boundedDecoderConcreteTests :
    decodeStep starkBudget (initBudget starkBudget) (.beginSeq (some 100000)) = none ∧
    decodeStep starkBudget (initBudget starkBudget) (.beginSeq (some 20000)) = none ∧
    decodeStep layerBudget (initBudget layerBudget) (.beginSeq (some 20000)) = none ∧
    decodeExactOk [0x80, 0x00] [0x00] [] = false ∧
    decodeZeroPaddedOk [0x80, 0x00] [0x00] [0x00] = false ∧
    decodeZeroPaddedOk [0x01, 0x05] [0x01, 0x05] [0, 0, 0, 1] = false ∧
    decodeZeroPaddedOk [0x01, 0x05] [0x01, 0x05] [0, 0, 0, 0] = true ∧
    checkedCFunctions = 11 := by
  decide +kernel

end Ghost.FfiBounds

#print axioms Ghost.FfiBounds.goSizesAgree
#print axioms Ghost.FfiBounds.nocgoObservationsHold
#print axioms Ghost.FfiBounds.preimageObservationsMatch
#print axioms Ghost.FfiBounds.envelopeObservationsMatch
#print axioms Ghost.FfiBounds.pinnedProductionKeysAccepted
#print axioms Ghost.FfiBounds.boundedDecoderConcreteTests
