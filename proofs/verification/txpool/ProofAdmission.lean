import PoolCapacity

namespace Ghost.TxPool

/-! ### Part 1: Public-root (`0x56`) count bound and non-retention in `ghostpool` -/

/-- Exact minimum binding-transaction intrinsic gas in `ghostpool.minBindingTxGas`:
    ML-DSA-44 (`0x0001`) = `21000 + 16 * (2 + 1312) = 42024`,
    ML-DSA-44 rescue (`0x0003`) = `21000 + 16 * (2 + 1344) = 42536`. -/
def computedMinBindingGas : Nat :=
  Nat.min (txGas + accountTxSigByteGas * (2 + ghostMLDSA44PublicKeySize))
          (txGas + accountTxSigByteGas * (2 + ghostRescuePublicKeySize))

theorem minBindingGasMatchesLayout :
    computedMinBindingGas = minBindingTxGas ∧
    minBindingTxGas = 42024 ∧
    slhBindingTxGas = 21544 ∧
    slhBindingTxGas < minBindingTxGas := by
  decide

/-- The live ML-DSA divisor (`42024`) is strictly tighter than the legacy
    SLH-DSA divisor (`21544`) for every block gas limit. -/
theorem publicRootBoundTighterThanLegacyDivisor (gasLimit : Nat) :
    gasLimit / minBindingTxGas ≤ gasLimit / slhBindingTxGas := by
  have hpos : 0 < slhBindingTxGas := by decide
  have hle : slhBindingTxGas ≤ minBindingTxGas := by decide
  exact Nat.div_le_div_left hle hpos

theorem publicRootBoundImpliesBlockGas (gasLimit count : Nat)
    (h : count ≤ gasLimit / minBindingTxGas) :
    count * minBindingTxGas ≤ gasLimit := by
  have hpos : 0 < minBindingTxGas := by decide
  exact (Nat.le_div_iff_mul_le hpos).mp h

theorem maxBlockPublicRootLimit :
    maxBlockGasLimit / minBindingTxGas = 713 ∧
    713 * minBindingTxGas ≤ maxBlockGasLimit ∧
    maxBlockGasLimit < 714 * minBindingTxGas := by
  decide

inductive PublicRootVerifierAnswer where
  | valid
  | invalidProof
  | unsupported
deriving DecidableEq, Repr

inductive PublicRootVerdict where
  | errAlreadyKnown
  | errChecksBusy
  | errLength
  | errVersion
  | errChainID
  | errCount
  | errStateBinding
  | errUnsupported
  | errProof
  | errNotPooled
deriving DecidableEq, Repr

structure PublicRootStepResult where
  verdict : PublicRootVerdict
  stateRead : Bool
  verified : Bool
  peerCharged : Bool
  remembered : Bool
  heldAfter : List Nat
deriving DecidableEq, Repr

/-- Staged public-root admission (`ghostpool.Pool.admitPublicRoot` + `addPublicRoot`).
    Notice that no branch ever inserts the root into `held`. -/
def admitPublicRoot (held : List Nat) (inFlightCount : Nat) (alreadyInFlight : Bool)
    (headGasLimit : Nat) (count : Nat) (versionOk chainIdOk stateBindingsOk : Bool)
    (verifierAns : PublicRootVerifierAnswer) : PublicRootStepResult :=
  if alreadyInFlight then
    ⟨.errAlreadyKnown, false, false, false, false, held⟩
  else if inFlightCount ≥ maxValidations then
    ⟨.errChecksBusy, false, false, false, false, held⟩
  else if count = 0 then
    ⟨.errLength, false, false, false, true, held⟩
  else if !versionOk then
    ⟨.errVersion, false, false, false, true, held⟩
  else if !chainIdOk then
    ⟨.errChainID, false, false, false, true, held⟩
  else if count > headGasLimit / minBindingTxGas then
    ⟨.errCount, false, false, false, false, held⟩
  else if !stateBindingsOk then
    ⟨.errStateBinding, true, false, false, false, held⟩
  else match verifierAns with
    | .unsupported => ⟨.errUnsupported, true, false, false, false, held⟩
    | .invalidProof => ⟨.errProof, true, true, true, true, held⟩
    | .valid => ⟨.errNotPooled, true, true, false, true, held⟩

theorem publicRootZeroRefusedBeforeVerify (held : List Nat) (inf : Nat)
    (vOk cOk sOk : Bool) (ans : PublicRootVerifierAnswer) (hinf : inf < maxValidations) :
    let res := admitPublicRoot held inf false maxBlockGasLimit 0 vOk cOk sOk ans
    res.verdict = .errLength ∧ res.stateRead = false ∧ res.verified = false ∧
    res.peerCharged = false ∧ res.heldAfter = held := by
  have hni : ¬ (inf ≥ maxValidations) := by omega
  simp [admitPublicRoot, hni]

theorem publicRootOverLimitRefusedBeforeVerify (held : List Nat) (inf gasLimit count : Nat)
    (sOk : Bool) (ans : PublicRootVerifierAnswer)
    (hinf : inf < maxValidations) (hpos : 1 ≤ count)
    (hover : gasLimit / minBindingTxGas < count) :
    let res := admitPublicRoot held inf false gasLimit count true true sOk ans
    res.verdict = .errCount ∧ res.stateRead = false ∧ res.verified = false ∧
    res.peerCharged = false ∧ res.heldAfter = held := by
  have hni : ¬ (inf ≥ maxValidations) := by omega
  have hc0 : count ≠ 0 := by omega
  simp [admitPublicRoot, hni, hc0, hover]

theorem publicRootUnmatchedStateRefusedBeforeVerify (held : List Nat) (inf gasLimit count : Nat)
    (ans : PublicRootVerifierAnswer)
    (hinf : inf < maxValidations) (hpos : 1 ≤ count)
    (hfit : count ≤ gasLimit / minBindingTxGas) :
    let res := admitPublicRoot held inf false gasLimit count true true false ans
    res.verdict = .errStateBinding ∧ res.verified = false ∧
    res.peerCharged = false ∧ res.heldAfter = held := by
  have hni : ¬ (inf ≥ maxValidations) := by omega
  have hc0 : count ≠ 0 := by omega
  have hle : ¬ (count > gasLimit / minBindingTxGas) := by omega
  simp [admitPublicRoot, hni, hc0, hle]

theorem publicRootNeverRetained (held : List Nat) (inf : Nat) (dup : Bool)
    (gasLimit count : Nat) (vOk cOk sOk : Bool) (ans : PublicRootVerifierAnswer) :
    (admitPublicRoot held inf dup gasLimit count vOk cOk sOk ans).heldAfter = held := by
  unfold admitPublicRoot
  cases ans <;> repeat (first | split | rfl)

theorem publicRootUnsupportedNotPenalized (held : List Nat) (inf gasLimit count : Nat)
    (hinf : inf < maxValidations) (hpos : 1 ≤ count)
    (hfit : count ≤ gasLimit / minBindingTxGas) :
    let res := admitPublicRoot held inf false gasLimit count true true true .unsupported
    res.verdict = .errUnsupported ∧ res.peerCharged = false ∧
    res.remembered = false ∧ res.heldAfter = held := by
  have hni : ¬ (inf ≥ maxValidations) := by omega
  have hc0 : count ≠ 0 := by omega
  have hle : ¬ (count > gasLimit / minBindingTxGas) := by omega
  simp [admitPublicRoot, hni, hc0, hle]

/-! ### Part 2: Verifier panic isolation & ProofGate / ProofPeers bounds (`proofcheck.go`) -/

inductive SigOrigin where
  | peer
  | rpc
deriving DecidableEq, Repr

/-- Underlying `ghostpriv.VerifyPreimage` outcome mapped by `ProofGate.Check`. -/
inductive PreimageOutcome where
  | ok
  | noVerifier
  | statementUnsupported
  | preimageDomain
  | verifierPanic
  | badProof
deriving DecidableEq, Repr

inductive ProofGateVerdict where
  | accepted
  | errProofRejectedBefore
  | errOversizedData
  | errProofTxOversized
  | errProofFailed
  | errProofSenderBarred
  | errProofSenderBusy
  | errProofBusy
  | errProofUnsupported
deriving DecidableEq, Repr

/-- `txpool.ProofCharged` in `core/txpool/proofcheck.go`. -/
def proofCharged : ProofGateVerdict → Bool
  | .errProofFailed => true
  | .errProofRejectedBefore => true
  | .errProofTxOversized => true
  | _ => false

structure SenderQuota where
  head : Nat
  checks : Nat
  barred : Nat
deriving DecidableEq, Repr

structure ProofGateState where
  head : Nat
  checks : Nat
  peerChecks : Nat
  sender : Nat → SenderQuota
  rejected : List Nat
  passed : List Nat

def proofGateInit (head : Nat) : ProofGateState :=
  ⟨head, 0, 0, fun _ => ⟨head, 0, 0⟩, [], []⟩

/-- Single `ProofGate.Check` execution matching lines 227–310 of `core/txpool/proofcheck.go`. -/
def proofGateCheck (g : ProofGateState) (origin : SigOrigin) (head number fromAddr txHash : Nat)
    (hasInput decodeOk slotFree : Bool) (outcome : PreimageOutcome) :
    ProofGateState × ProofGateVerdict :=
  if g.rejected.contains txHash then
    (g, .errProofRejectedBefore)
  else if g.passed.contains txHash then
    (g, .accepted)
  else if !hasInput then
    (g, .errOversizedData)
  else if !decodeOk then
    ({ g with rejected := txHash :: g.rejected }, .errProofFailed)
  else
    let checks0 := if head == g.head then g.checks else 0
    let peerChecks0 := if head == g.head then g.peerChecks else 0
    let sq0 := g.sender fromAddr
    let sChecks0 := if sq0.head == head then sq0.checks else 0
    if number < sq0.barred then
      (g, .errProofSenderBarred)
    else if sChecks0 ≥ proofSenderChecksPerHead then
      (g, .errProofSenderBusy)
    else if checks0 ≥ proofChecksPerHead then
      (g, .errProofBusy)
    else if origin == .peer && peerChecks0 ≥ proofChecksPerHead - proofRPCChecksPerHead then
      (g, .errProofBusy)
    else if !slotFree then
      (g, .errProofBusy)
    else
      let checks1 := checks0 + 1
      let peerChecks1 := if origin == .peer then peerChecks0 + 1 else peerChecks0
      let sq1 : SenderQuota := ⟨head, sChecks0 + 1, sq0.barred⟩
      let gBase : ProofGateState :=
        { g with
          head := head,
          checks := checks1,
          peerChecks := peerChecks1,
          sender := fun a => if a == fromAddr then sq1 else g.sender a }
      match outcome with
      | .ok =>
        ({ gBase with passed := txHash :: gBase.passed }, .accepted)
      | .noVerifier | .statementUnsupported | .preimageDomain | .verifierPanic =>
        -- Local verifier fault or unsupported statement: ErrProofUnsupported,
        -- NOT cached in rejected, sender NOT barred, peer NOT charged.
        (gBase, .errProofUnsupported)
      | .badProof =>
        let newBar := Nat.max (number + proofSenderBarBlocks) sq1.barred
        let sqBar : SenderQuota := { sq1 with barred := newBar }
        ({ gBase with
           sender := fun a => if a == fromAddr then sqBar else g.sender a,
           rejected := txHash :: gBase.rejected }, .errProofFailed)

def isUnverifiableOutcome : PreimageOutcome → Bool
  | .noVerifier | .statementUnsupported | .preimageDomain | .verifierPanic => true
  | _ => false

/-- Core `5660d223` theorem: a verifier panic (or any unsupported/unverifiable
    verifier fault) maps to `ErrProofUnsupported`, is NEVER charged to peers,
    NEVER caches the transaction in `rejected`, NEVER marks it `passed`, and
    NEVER bars the sender. -/
theorem verifierPanicMapsToUnsupported (g : ProofGateState) (origin : SigOrigin)
    (head number fromAddr txHash : Nat) (outcome : PreimageOutcome)
    (hunv : isUnverifiableOutcome outcome = true)
    (hnotRej : g.rejected.contains txHash = false)
    (hnotPass : g.passed.contains txHash = false)
    (hnotBarred : (g.sender fromAddr).barred ≤ number)
    (hsCap : (if (g.sender fromAddr).head == head then (g.sender fromAddr).checks else 0) < proofSenderChecksPerHead)
    (hgCap : (if head == g.head then g.checks else 0) < proofChecksPerHead)
    (hpCap : origin = .peer → (if head == g.head then g.peerChecks else 0) < proofChecksPerHead - proofRPCChecksPerHead) :
    let (g', verdict) := proofGateCheck g origin head number fromAddr txHash true true true outcome
    verdict = .errProofUnsupported ∧
    proofCharged verdict = false ∧
    g'.rejected = g.rejected ∧
    g'.passed = g.passed ∧
    (g'.sender fromAddr).barred = (g.sender fromAddr).barred := by
  have hnb : ¬ (number < (g.sender fromAddr).barred) := by omega
  have hsc : ¬ ((if (g.sender fromAddr).head == head then (g.sender fromAddr).checks else 0) ≥ proofSenderChecksPerHead) := by omega
  have hgc : ¬ ((if head == g.head then g.checks else 0) ≥ proofChecksPerHead) := by omega
  have hpc : (origin == .peer && decide ((if head == g.head then g.peerChecks else 0) ≥ proofChecksPerHead - proofRPCChecksPerHead)) = false := by
    cases origin
    · simp only [beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not]
      have := hpCap rfl; omega
    · simp
  cases outcome <;> simp [isUnverifiableOutcome] at hunv
  all_goals
    unfold proofGateCheck
    simp only [hnotRej, hnotPass, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
      hnb, hsc, hgc, hpc, proofCharged, beq_self_eq_true, and_self]

theorem badProofPenalizesAndBars (g : ProofGateState) (origin : SigOrigin)
    (head number fromAddr txHash : Nat)
    (hnotRej : g.rejected.contains txHash = false)
    (hnotPass : g.passed.contains txHash = false)
    (hnotBarred : (g.sender fromAddr).barred ≤ number)
    (hsCap : (if (g.sender fromAddr).head == head then (g.sender fromAddr).checks else 0) < proofSenderChecksPerHead)
    (hgCap : (if head == g.head then g.checks else 0) < proofChecksPerHead)
    (hpCap : origin = .peer → (if head == g.head then g.peerChecks else 0) < proofChecksPerHead - proofRPCChecksPerHead) :
    let (g', verdict) := proofGateCheck g origin head number fromAddr txHash true true true .badProof
    verdict = .errProofFailed ∧
    proofCharged verdict = true ∧
    txHash ∈ g'.rejected ∧
    number + proofSenderBarBlocks ≤ (g'.sender fromAddr).barred := by
  have hnb : ¬ (number < (g.sender fromAddr).barred) := by omega
  have hsc : ¬ ((if (g.sender fromAddr).head == head then (g.sender fromAddr).checks else 0) ≥ proofSenderChecksPerHead) := by omega
  have hgc : ¬ ((if head == g.head then g.checks else 0) ≥ proofChecksPerHead) := by omega
  have hpc : (origin == .peer && decide ((if head == g.head then g.peerChecks else 0) ≥ proofChecksPerHead - proofRPCChecksPerHead)) = false := by
    cases origin
    · simp only [beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not]
      have := hpCap rfl; omega
    · simp
  unfold proofGateCheck
  simp only [hnotRej, hnotPass, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
    hnb, hsc, hgc, hpc, proofCharged, beq_self_eq_true]
  exact ⟨trivial, trivial, List.mem_cons_self, Nat.le_max_left _ _⟩

def ProofGateInv (g : ProofGateState) : Prop :=
  g.checks ≤ proofChecksPerHead ∧
  g.peerChecks ≤ proofChecksPerHead - proofRPCChecksPerHead ∧
  g.peerChecks ≤ g.checks ∧
  (∀ a, (g.sender a).checks ≤ proofSenderChecksPerHead)

theorem proofGateInitInv (head : Nat) : ProofGateInv (proofGateInit head) := by
  simp [ProofGateInv, proofGateInit]

theorem proofGateStepInv (g : ProofGateState) (inv : ProofGateInv g)
    (origin : SigOrigin) (head number fromAddr txHash : Nat)
    (hasIn decOk slotFree : Bool) (outcome : PreimageOutcome) :
    ProofGateInv (proofGateCheck g origin head number fromAddr txHash hasIn decOk slotFree outcome).1 := by
  rcases inv with ⟨hchk, hpchk, hple, hsend⟩
  unfold proofGateCheck
  cases h1 : g.rejected.contains txHash with
  | true => simp only [↓reduceIte]; exact ⟨hchk, hpchk, hple, hsend⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases h2 : g.passed.contains txHash with
  | true => simp only [↓reduceIte]; exact ⟨hchk, hpchk, hple, hsend⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hasIn
  · simp only [Bool.not_false, ↓reduceIte]; exact ⟨hchk, hpchk, hple, hsend⟩
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases decOk
  · simp only [Bool.not_false, ↓reduceIte]; exact ⟨hchk, hpchk, hple, hsend⟩
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : number < (g.sender fromAddr).barred
  · simp only [h3, ↓reduceIte]; exact ⟨hchk, hpchk, hple, hsend⟩
  simp only [h3, ↓reduceIte]
  by_cases h4 : (if (g.sender fromAddr).head == head then (g.sender fromAddr).checks else 0) ≥ proofSenderChecksPerHead
  · simp only [h4, ↓reduceIte]; exact ⟨hchk, hpchk, hple, hsend⟩
  simp only [h4, ↓reduceIte]
  by_cases h5 : (if head == g.head then g.checks else 0) ≥ proofChecksPerHead
  · simp only [h5, ↓reduceIte]; exact ⟨hchk, hpchk, hple, hsend⟩
  simp only [h5, ↓reduceIte]
  cases h6 : (origin == .peer && decide ((if head == g.head then g.peerChecks else 0) ≥ proofChecksPerHead - proofRPCChecksPerHead)) with
  | true => simp only [↓reduceIte]; exact ⟨hchk, hpchk, hple, hsend⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases slotFree
  · simp only [Bool.not_false, ↓reduceIte]; exact ⟨hchk, hpchk, hple, hsend⟩
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hchk1 : (if head == g.head then g.checks else 0) + 1 ≤ proofChecksPerHead := by omega
  have hpchk1 : (if origin == .peer then (if head == g.head then g.peerChecks else 0) + 1
                 else (if head == g.head then g.peerChecks else 0)) ≤
                proofChecksPerHead - proofRPCChecksPerHead := by
    cases origin
    · simp only [beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not] at h6
      simp only [beq_self_eq_true, ↓reduceIte]
      omega
    · have hrpc : (SigOrigin.rpc == SigOrigin.peer) = false := rfl
      simp only [hrpc, Bool.false_eq_true, ↓reduceIte]
      split
      · exact hpchk
      · omega
  have hple1 : (if origin == .peer then (if head == g.head then g.peerChecks else 0) + 1
                else (if head == g.head then g.peerChecks else 0)) ≤
               (if head == g.head then g.checks else 0) + 1 := by
    cases origin
    · simp only [beq_self_eq_true, ↓reduceIte]
      split <;> omega
    · have hrpc : (SigOrigin.rpc == SigOrigin.peer) = false := rfl
      simp only [hrpc, Bool.false_eq_true, ↓reduceIte]
      split <;> omega
  have hsend1 : ∀ a, (if a == fromAddr then
      (⟨head, (if (g.sender fromAddr).head == head then (g.sender fromAddr).checks else 0) + 1,
        (g.sender fromAddr).barred⟩ : SenderQuota)
      else g.sender a).checks ≤ proofSenderChecksPerHead := by
    intro a
    split
    · dsimp only; omega
    · exact hsend a
  cases outcome
  · exact ⟨hchk1, hpchk1, hple1, hsend1⟩
  · exact ⟨hchk1, hpchk1, hple1, hsend1⟩
  · exact ⟨hchk1, hpchk1, hple1, hsend1⟩
  · exact ⟨hchk1, hpchk1, hple1, hsend1⟩
  · exact ⟨hchk1, hpchk1, hple1, hsend1⟩
  · refine ⟨hchk1, hpchk1, hple1, ?_⟩
    intro a
    dsimp only
    split
    · dsimp only; omega
    · exact hsend a

/-- Peer failure tracker (`txpool.ProofPeers`): head changes refill `tokens` to
    `proofPeerBudget` (4), while `failed` is monotonic and never forgiven across heads. -/
structure ProofPeerRecord where
  head : Nat
  tokens : Nat
  failed : Nat
deriving DecidableEq, Repr

inductive ProofPeerOp where
  | take (head : Nat)
  | fail (head : Nat)
deriving DecidableEq, Repr

def proofPeerInit (head : Nat) : ProofPeerRecord :=
  ⟨head, proofPeerBudget, 0⟩

def proofPeerAt (r : ProofPeerRecord) (head : Nat) : ProofPeerRecord :=
  if r.head == head then r else { r with head := head, tokens := proofPeerBudget }

def proofPeerStep (r : ProofPeerRecord) : ProofPeerOp → ProofPeerRecord × Bool
  | .take h =>
    let r1 := proofPeerAt r h
    if r1.tokens = 0 then (r1, false) else ({ r1 with tokens := r1.tokens - 1 }, true)
  | .fail h =>
    let r1 := proofPeerAt r h
    let f' := r1.failed + 1
    ({ r1 with failed := f' }, decide (f' ≥ proofFailLimit))

theorem proofPeerFailMonotone (r : ProofPeerRecord) (ops : List ProofPeerOp) :
    r.failed ≤ (ops.foldl (fun acc op => (proofPeerStep acc op).1) r).failed ∧
    (ops.foldl (fun acc op => (proofPeerStep acc op).1) r).tokens ≤
      max r.tokens proofPeerBudget := by
  induction ops generalizing r with
  | nil => exact ⟨Nat.le_refl _, Nat.le_max_left _ _⟩
  | cons op rest ih =>
    cases op with
    | take h =>
      have h1 : r.failed ≤ (proofPeerStep r (.take h)).1.failed ∧
                (proofPeerStep r (.take h)).1.tokens ≤ max r.tokens proofPeerBudget := by
        unfold proofPeerStep proofPeerAt
        cases he : (r.head == h)
        · simp only [he, Bool.false_eq_true, ↓reduceIte]
          split <;> dsimp only <;> omega
        · simp only [he, ↓reduceIte]
          split <;> dsimp only <;> omega
      have h2 := ih (proofPeerStep r (.take h)).1
      exact ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h2.2 (by omega)⟩
    | fail h =>
      have h1 : r.failed ≤ (proofPeerStep r (.fail h)).1.failed ∧
                (proofPeerStep r (.fail h)).1.tokens ≤ max r.tokens proofPeerBudget := by
        unfold proofPeerStep proofPeerAt
        cases he : (r.head == h)
        · simp only [he, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [he, ↓reduceIte]; omega
      have h2 := ih (proofPeerStep r (.fail h)).1
      exact ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h2.2 (by omega)⟩

/-! ### Part 3: Oversized `0x52` size classes and statement-checker pre-admission bounds -/

inductive ProofTxSizeVerdict where
  | ordinaryOk
  | proofClassProvisional
  | oversizedData
  | proofTxOversized
deriving DecidableEq, Repr

/-- Exact `txpool.CheckProofTxSize` + `txpool.ProofTxInput` shape check. -/
def checkProofTxSize (txType : Nat) (hasTo : Bool) (size dataLen : Nat) : ProofTxSizeVerdict :=
  if size ≤ accountTxMaxBytes then
    .ordinaryOk
  else if size > proofTxMaxBytes then
    .proofTxOversized
  else if txType == ghostAccountTxType && hasTo && decide (preimageInputSize ≤ dataLen) then
    .proofClassProvisional
  else
    .oversizedData

def sizeVerdictCharged : ProofTxSizeVerdict → Bool
  | .proofTxOversized => true
  | _ => false

/-- Statement-checker precompile gas:
    `PreimageVerifyGas + ceil(inputBytes / 32) * StatementCheckerWordGas`. -/
def statementCheckerGas (inputBytes : Nat) : Nat :=
  preimageVerifyGas + ((inputBytes + 31) / 32) * statementCheckerWordGas

theorem aboveProofMaxAlwaysCharged (txType : Nat) (hasTo : Bool) (size dataLen : Nat)
    (hover : proofTxMaxBytes < size) :
    checkProofTxSize txType hasTo size dataLen = .proofTxOversized ∧
    sizeVerdictCharged .proofTxOversized = true := by
  have h1 : ¬ (size ≤ accountTxMaxBytes) := by
    have : accountTxMaxBytes < proofTxMaxBytes := by decide
    omega
  simp [checkProofTxSize, h1, hover, sizeVerdictCharged]

theorem betweenCapsRequiresPreimageShape (txType : Nat) (hasTo : Bool) (size dataLen : Nat)
    (hlo : accountTxMaxBytes < size) (hhi : size ≤ proofTxMaxBytes) :
    checkProofTxSize txType hasTo size dataLen = .proofClassProvisional ↔
      (txType = ghostAccountTxType ∧ hasTo = true ∧ preimageInputSize ≤ dataLen) := by
  have h1 : ¬ (size ≤ accountTxMaxBytes) := by omega
  have h2 : ¬ (size > proofTxMaxBytes) := by omega
  unfold checkProofTxSize
  simp only [h1, h2, ↓reduceIte]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    simp [hc]
  · rename_i hnc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and] at hnc
    constructor
    · intro h; cases h
    · intro ⟨ht, hto, hd⟩; exact absurd hd (hnc ⟨ht, hto⟩)

theorem preimageFitsSizeClass :
    accountTxMaxBytes < preimageInputSize ∧
    preimageInputSize < proofTxMaxBytes ∧
    statementCheckerGas preimageInputSize = 562300 ∧
    statementCheckerGas preimageInputSize < minBlockGasLimit := by
  decide

theorem statementCheckerGasBounded (inputBytes : Nat) (h : inputBytes ≤ proofTxMaxBytes) :
    statementCheckerGas inputBytes ≤ statementCheckerGas proofTxMaxBytes ∧
    statementCheckerGas proofTxMaxBytes < minBlockGasLimit := by
  constructor
  · unfold statementCheckerGas
    have hdiv : (inputBytes + 31) / 32 ≤ (proofTxMaxBytes + 31) / 32 :=
      Nat.div_le_div_right (by omega)
    have hmul := Nat.mul_le_mul_right statementCheckerWordGas hdiv
    omega
  · decide

theorem sigVerifierSharesSum :
    let peers := sigVerifyQueue * 3 / 4
    let rpc := sigVerifyQueue - peers
    peers = 192 ∧ rpc = 64 ∧ peers + rpc = sigVerifyQueue := by
  decide

end Ghost.TxPool

#print axioms Ghost.TxPool.minBindingGasMatchesLayout
#print axioms Ghost.TxPool.publicRootBoundTighterThanLegacyDivisor
#print axioms Ghost.TxPool.publicRootBoundImpliesBlockGas
#print axioms Ghost.TxPool.maxBlockPublicRootLimit
#print axioms Ghost.TxPool.publicRootZeroRefusedBeforeVerify
#print axioms Ghost.TxPool.publicRootOverLimitRefusedBeforeVerify
#print axioms Ghost.TxPool.publicRootUnmatchedStateRefusedBeforeVerify
#print axioms Ghost.TxPool.publicRootNeverRetained
#print axioms Ghost.TxPool.publicRootUnsupportedNotPenalized
#print axioms Ghost.TxPool.verifierPanicMapsToUnsupported
#print axioms Ghost.TxPool.badProofPenalizesAndBars
#print axioms Ghost.TxPool.proofGateInitInv
#print axioms Ghost.TxPool.proofGateStepInv
#print axioms Ghost.TxPool.proofPeerFailMonotone
#print axioms Ghost.TxPool.aboveProofMaxAlwaysCharged
#print axioms Ghost.TxPool.betweenCapsRequiresPreimageShape
#print axioms Ghost.TxPool.preimageFitsSizeClass
#print axioms Ghost.TxPool.statementCheckerGasBounded
#print axioms Ghost.TxPool.sigVerifierSharesSum
