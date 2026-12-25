import FfiLayout
import DecodeBounds

namespace Ghost.FfiBounds

/-- Every outcome class produced inside the Rust FFI entry points
    (`proofs/src/ffi.rs` and `ghostverifier/src/lib.rs`). -/
inductive RustOutcome where
  | ok
  | rejectedProof
  | malformedProof
  | badArgument
  | panicked
deriving DecidableEq

/-- Exact `i32` status returned across the C ABI. -/
def rustToStatus : RustOutcome → Int
  | .ok => (statusAccepted : Int)
  | .rejectedProof => (statusRejected : Int)
  | .malformedProof => (statusMalformedInput : Int)
  | .badArgument => (statusBadArgument : Int)
  | .panicked => (statusPanicked : Int)

/-- Models `std::panic::catch_unwind(...).unwrap_or(GHOST_PROOFS_PANICKED)`:
    an unwound panic (`none`) never escapes across C ABI and always yields
    `GHOST_PROOFS_PANICKED` (`4`). -/
def catchUnwind : Option RustOutcome → Int
  | none => (statusPanicked : Int)
  | some r => rustToStatus r

/-- Classification of any `C.int32_t` return code in `verifier_cgo.go`
    (`VerifyReveal`, `VerifyHold`, `verifyRoot`, and `ghostStatusName`). -/
inductive GoStatusClass where
  | accepted
  | rejectedStatus
  | malformedStatus
  | badArgStatus
  | panickedStatus
  | unknownStatus (code : Int)
deriving DecidableEq

/-- Models `switch status` and `ghostStatusName` in `core/ghostpriv/verifier_cgo.go`.
    Notice that ONLY `0` is `accepted`, ONLY `4` produces `"verifier panicked"`,
    and every other signed integer (negative or `≥ 5`) maps to `unknownStatus`. -/
def goClassifyStatus (code : Int) : GoStatusClass :=
  if code == (statusAccepted : Int) then .accepted
  else if code == (statusRejected : Int) then .rejectedStatus
  else if code == (statusMalformedInput : Int) then .malformedStatus
  else if code == (statusBadArgument : Int) then .badArgStatus
  else if code == (statusPanicked : Int) then .panickedStatus
  else .unknownStatus code

/-- Result returned by a `ghostpriv.Verifier.VerifyReveal` call. -/
inductive GoVerifyResult where
  | ok
  | errNoVerifier
  | errStatementUnsupported
  | errProofStatement
  | errProofRejected (cls : GoStatusClass)
  | errVerifierPanic
deriving DecidableEq

/-- Models `ghostVerifier.VerifyReveal` in `core/ghostpriv/verifier_cgo.go`:
    rejects `nil` inputs, unsupported statements, and invalid proof lengths
    before calling C, then accepts ONLY `GHOST_PROOFS_ACCEPTED` (`0`). -/
def goCgoVerify (inputsPresent statementSupported proofLenValid : Bool) (cStatus : Int) :
    GoVerifyResult :=
  if !inputsPresent then
    .errProofStatement
  else if !statementSupported then
    .errStatementUnsupported
  else if !proofLenValid then
    .errProofRejected .malformedStatus
  else match goClassifyStatus cStatus with
    | .accepted => .ok
    | cls => .errProofRejected cls

/-- Result returned by `VerifyPreimage` in `core/ghostpriv/preimage.go`. -/
inductive PreimageResult where
  | accepted
  | errInput
  | errDomain
  | errNoVerifier
  | errUnsupported
  | errVerifierPanic
  | errPreimageProof
deriving DecidableEq

/-- Exact error-routing logic of `VerifyPreimage` in `core/ghostpriv/preimage.go`
    (including the panic-to-`ErrVerifierPanic` check via `errors.Is(err, ErrVerifierPanic)`
    or `strings.Contains(err.Error(), "verifier panicked")`). -/
def verifyPreimage (inputOk domainOk preimageSupported : Bool) (vRes : GoVerifyResult) :
    PreimageResult :=
  if !inputOk then
    .errInput
  else if !domainOk then
    .errDomain
  else if !preimageSupported then
    .errUnsupported
  else match vRes with
    | .ok => .accepted
    | .errNoVerifier => .errNoVerifier
    | .errStatementUnsupported => .errUnsupported
    | .errVerifierPanic => .errVerifierPanic
    | .errProofRejected .panickedStatus => .errVerifierPanic
    | .errProofRejected _ => .errPreimageProof
    | .errProofStatement => .errPreimageProof

/-- EVM statement checker (`0x61`) outcome in `core/vm/statement_checker.go`. -/
inductive EvmCheckerOutcome where
  | returnOne
  | returnZero
  | revertKeepGas
  | unverifiableStickyZeroGas
deriving DecidableEq

/-- Exact switch on `verr` in `callStatementChecker` (`core/vm/statement_checker.go`):
    `nil` returns `1`; input/domain errors revert keeping leftover gas;
    `ErrNoVerifier`, `ErrStatementUnsupported`, and `ErrVerifierPanic` set
    sticky `evm.unverifiable`, burn all gas, and fail closed without returning `0`;
    only ordinary proof rejection returns `0`. -/
def evalStatementChecker : PreimageResult → EvmCheckerOutcome
  | .accepted => .returnOne
  | .errInput => .revertKeepGas
  | .errDomain => .revertKeepGas
  | .errNoVerifier => .unverifiableStickyZeroGas
  | .errUnsupported => .unverifiableStickyZeroGas
  | .errVerifierPanic => .unverifiableStickyZeroGas
  | .errPreimageProof => .returnZero

/-- Transaction-pool `ProofGate.Check` outcome in `core/txpool/proofcheck.go`. -/
inductive PoolOutcome where
  | poolPass
  | poolUnsupportedNoPenalty
  | poolFailedPenalize
deriving DecidableEq

/-- Exact switch in `ProofGate.Check` (`core/txpool/proofcheck.go`):
    local verifier unavailability or caught panic maps to `ErrProofUnsupported`,
    never charging peers, barring senders, or caching rejection. -/
def evalProofGate : PreimageResult → PoolOutcome
  | .accepted => .poolPass
  | .errNoVerifier => .poolUnsupportedNoPenalty
  | .errUnsupported => .poolUnsupportedNoPenalty
  | .errDomain => .poolUnsupportedNoPenalty
  | .errVerifierPanic => .poolUnsupportedNoPenalty
  | .errInput => .poolFailedPenalize
  | .errPreimageProof => .poolFailedPenalize

theorem rustOutcomeStatusInjective (r1 r2 : RustOutcome)
    (h : rustToStatus r1 = rustToStatus r2) : r1 = r2 := by
  cases r1 <;> cases r2 <;> first | rfl | (simp [rustToStatus, statusAccepted, statusRejected, statusMalformedInput, statusBadArgument, statusPanicked] at h)

theorem rustOutcomeZeroIffOk (r : RustOutcome) :
    rustToStatus r = (statusAccepted : Int) ↔ r = .ok := by
  cases r <;> decide

theorem catchUnwindPanicStatus : catchUnwind none = (statusPanicked : Int) := rfl

theorem catchUnwindAcceptedIff (res : Option RustOutcome) :
    catchUnwind res = (statusAccepted : Int) ↔ res = some .ok := by
  cases res with
  | none => decide
  | some r => cases r <;> decide

theorem onlyZeroAccepted (code : Int) :
    goClassifyStatus code = .accepted ↔ code = (statusAccepted : Int) := by
  unfold goClassifyStatus
  by_cases h0 : code = (statusAccepted : Int)
  · simp [h0]
  · simp only [beq_iff_eq, h0, ↓reduceIte, iff_false]
    split
    · intro hc; cases hc
    · split
      · intro hc; cases hc
      · split
        · intro hc; cases hc
        · split
          · intro hc; cases hc
          · intro hc; cases hc

theorem onlyFourPanicked (code : Int) :
    goClassifyStatus code = .panickedStatus ↔ code = (statusPanicked : Int) := by
  unfold goClassifyStatus
  by_cases h0 : code = (statusAccepted : Int)
  · subst h0; decide
  · by_cases h1 : code = (statusRejected : Int)
    · subst h1; decide
    · by_cases h2 : code = (statusMalformedInput : Int)
      · subst h2; decide
      · by_cases h3 : code = (statusBadArgument : Int)
        · subst h3; decide
        · by_cases h4 : code = (statusPanicked : Int)
          · subst h4; decide
          · simp [h0, h1, h2, h3, h4]

theorem goCgoVerifyAcceptIff (inOk stOk lenOk : Bool) (code : Int) :
    goCgoVerify inOk stOk lenOk code = .ok ↔
      inOk = true ∧ stOk = true ∧ lenOk = true ∧ code = (statusAccepted : Int) := by
  unfold goCgoVerify
  cases inOk <;> cases stOk <;> cases lenOk
  case true.true.true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    rw [← onlyZeroAccepted code]
    cases h : goClassifyStatus code <;> simp
  all_goals simp

theorem goCgoNonZeroAlwaysRefused (inOk stOk lenOk : Bool) (code : Int)
    (hne : code ≠ (statusAccepted : Int)) :
    goCgoVerify inOk stOk lenOk code ≠ .ok := by
  intro h
  exact hne ((goCgoVerifyAcceptIff inOk stOk lenOk code).mp h).2.2.2

theorem preimageAcceptIff (inOk domOk sup : Bool) (vRes : GoVerifyResult) :
    verifyPreimage inOk domOk sup vRes = .accepted ↔
      inOk = true ∧ domOk = true ∧ sup = true ∧ vRes = .ok := by
  unfold verifyPreimage
  cases inOk <;> cases domOk <;> cases sup
  case true.true.true =>
    cases vRes with
    | errProofRejected cls => cases cls <;> simp
    | _ => simp
  all_goals simp

theorem cgoPanicBecomesUnverifiable (inOk domOk : Bool)
    (hin : inOk = true) (hdom : domOk = true) :
    verifyPreimage inOk domOk true (goCgoVerify true true true (catchUnwind none)) =
      .errVerifierPanic := by
  subst hin; subst hdom
  decide

theorem panicNeverAcceptedOrSilentZero (inOk domOk sup : Bool) :
    let pre := verifyPreimage inOk domOk sup (goCgoVerify true true true (catchUnwind none))
    evalStatementChecker pre ≠ .returnOne ∧
    evalStatementChecker pre ≠ .returnZero ∧
    evalProofGate pre ≠ .poolPass := by
  cases inOk <;> cases domOk <;> cases sup <;> decide

theorem panicAlwaysUnverifiableInEvmAndPool :
    let pre := verifyPreimage true true true (goCgoVerify true true true (catchUnwind none))
    evalStatementChecker pre = .unverifiableStickyZeroGas ∧
    evalProofGate pre = .poolUnsupportedNoPenalty := by
  decide

theorem directPanicNeverAcceptedOrSilentZero (inOk domOk sup : Bool) :
    let pre := verifyPreimage inOk domOk sup .errVerifierPanic
    evalStatementChecker pre ≠ .returnOne ∧
    evalStatementChecker pre ≠ .returnZero ∧
    evalProofGate pre ≠ .poolPass := by
  cases inOk <;> cases domOk <;> cases sup <;> decide

theorem unavailableNeverReturnsZero (sup : Bool) (vRes : GoVerifyResult)
    (hunavail : sup = false ∨ vRes = .errNoVerifier ∨ vRes = .errStatementUnsupported ∨
      vRes = .errVerifierPanic ∨ vRes = .errProofRejected .panickedStatus) :
    evalStatementChecker (verifyPreimage true true sup vRes) = .unverifiableStickyZeroGas := by
  rcases hunavail with rfl | rfl | rfl | rfl | rfl
  · simp [verifyPreimage, evalStatementChecker]
  · cases sup <;> decide
  · cases sup <;> decide
  · cases sup <;> decide
  · cases sup <;> decide

theorem checkerReturnOneIff (inOk domOk sup : Bool) (vRes : GoVerifyResult) :
    evalStatementChecker (verifyPreimage inOk domOk sup vRes) = .returnOne ↔
      inOk = true ∧ domOk = true ∧ sup = true ∧ vRes = .ok := by
  rw [← preimageAcceptIff inOk domOk sup vRes]
  cases verifyPreimage inOk domOk sup vRes <;> simp [evalStatementChecker]

theorem checkerReturnZeroOnlyOnProofReject (inOk domOk sup : Bool) (vRes : GoVerifyResult)
    (h : evalStatementChecker (verifyPreimage inOk domOk sup vRes) = .returnZero) :
    inOk = true ∧ domOk = true ∧ sup = true ∧
    vRes ≠ .ok ∧ vRes ≠ .errNoVerifier ∧ vRes ≠ .errStatementUnsupported ∧
    vRes ≠ .errVerifierPanic ∧ vRes ≠ .errProofRejected .panickedStatus := by
  cases inOk <;> cases domOk <;> cases sup
  case true.true.true =>
    cases vRes with
    | errProofRejected cls =>
      cases cls <;> simp [verifyPreimage, evalStatementChecker] at h ⊢
    | _ =>
      simp [verifyPreimage, evalStatementChecker] at h ⊢
  all_goals simp [verifyPreimage, evalStatementChecker] at h

end Ghost.FfiBounds

#print axioms Ghost.FfiBounds.rustOutcomeStatusInjective
#print axioms Ghost.FfiBounds.rustOutcomeZeroIffOk
#print axioms Ghost.FfiBounds.catchUnwindPanicStatus
#print axioms Ghost.FfiBounds.catchUnwindAcceptedIff
#print axioms Ghost.FfiBounds.onlyZeroAccepted
#print axioms Ghost.FfiBounds.onlyFourPanicked
#print axioms Ghost.FfiBounds.goCgoVerifyAcceptIff
#print axioms Ghost.FfiBounds.goCgoNonZeroAlwaysRefused
#print axioms Ghost.FfiBounds.preimageAcceptIff
#print axioms Ghost.FfiBounds.cgoPanicBecomesUnverifiable
#print axioms Ghost.FfiBounds.panicNeverAcceptedOrSilentZero
#print axioms Ghost.FfiBounds.panicAlwaysUnverifiableInEvmAndPool
#print axioms Ghost.FfiBounds.directPanicNeverAcceptedOrSilentZero
#print axioms Ghost.FfiBounds.unavailableNeverReturnsZero
#print axioms Ghost.FfiBounds.checkerReturnOneIff
#print axioms Ghost.FfiBounds.checkerReturnZeroOnlyOnProofReject
