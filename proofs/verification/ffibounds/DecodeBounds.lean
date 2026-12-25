import FfiLayout

namespace Ghost.FfiBounds

/-- Every C FFI verification entry point exposed by `proofs/src/ffi.rs` and
    `ghostverifier/src/lib.rs`. -/
inductive EntryPoint where
  | coinV1
  | coinV2
  | dataReveal
  | hold
  | policyReveal
  | knowAction
  | knowPreimage
  | bundleRoot
  | publicRoot
deriving DecidableEq

/-- First-buffer exact byte length required before reading:
    chain parameters (42 bytes) for individual/native/holding proofs,
    or a root verifier key (124 bytes) for bundle and public root proofs. -/
def arg1Expected : EntryPoint → Nat
  | .bundleRoot => rootKeyBytes
  | .publicRoot => rootKeyBytes
  | _ => chainParamsBytes

/-- Valid root-input buffer length: 11-byte binding header followed by `n`
    items of width `itemWidth` where `1 ≤ n < 2^32`. -/
def rootInputsLenOk (itemWidth len : Nat) : Bool :=
  decide (rootBindingBytes < len ∧
    (len - rootBindingBytes) % itemWidth = 0 ∧
    (len - rootBindingBytes) / itemWidth < 2 ^ 32)

/-- Second-buffer length guard for each C FFI entry point. -/
def arg2LenOk : EntryPoint → Nat → Bool
  | .coinV1, len => decide (len = coinRevealBytes)
  | .coinV2, len => decide (len = coinRevealV2Bytes)
  | .dataReveal, len => decide (len = dataRevealBytes)
  | .hold, len => decide (len = holdContextBytes)
  | .policyReveal, len => decide (len = policyRevealBytes)
  | .knowAction, len => decide (len = actionStatementBytes)
  | .knowPreimage, len => decide (len = preimageStatementBytes)
  | .bundleRoot, len => rootInputsLenOk revealPublicBytes len
  | .publicRoot, len => rootInputsLenOk publicTxBytes len

/-- Upper byte ceiling of the proof buffer at each C FFI entry point. -/
def proofCeiling : EntryPoint → Nat
  | .knowAction => actionProofBytes
  | .knowPreimage => actionProofBytes
  | .bundleRoot => proofFieldBytes
  | .publicRoot => proofFieldBytes
  | _ => proofMaxBytes

/-- Proof buffer length guard at each C FFI entry point:
    root proofs require the exact 1,638,400-byte field; native statements
    (`KNOW_ACTION_v1`, `KNOW_PREIMAGE_v1`) accept 1..1,411,072 bytes; all other
    standalone statements accept 1..2,097,152 bytes. -/
def proofLenOk : EntryPoint → Nat → Bool
  | .bundleRoot, len => decide (len = proofFieldBytes)
  | .publicRoot, len => decide (len = proofFieldBytes)
  | ep, len => decide (0 < len ∧ len ≤ proofCeiling ep)

/-- Exact C FFI pointer and length precheck before any slice read or decoding.
    Matches `verify_raw` / `root_raw` / `verify_root_unguarded` in
    `proofs/src/ffi.rs` and `ghostverifier/src/lib.rs`. -/
def ffiPrecheck (ep : EntryPoint) (p1 p2 p3 : Bool) (l1 l2 l3 : Nat) : Option Nat :=
  if !(p1 && p2 && p3) then
    some statusBadArgument
  else if l1 != arg1Expected ep then
    some statusBadArgument
  else match ep with
    | .bundleRoot | .publicRoot =>
      if l2 ≤ rootBindingBytes then
        some statusBadArgument
      else if !proofLenOk ep l3 then
        some statusMalformedInput
      else if !arg2LenOk ep l2 then
        some statusBadArgument
      else
        none
    | _ =>
      if !arg2LenOk ep l2 then
        some statusBadArgument
      else if !proofLenOk ep l3 then
        some statusMalformedInput
      else
        none

/-- Proof field width carried by the node transaction or checker input. -/
def nodeProofFieldLen : EntryPoint → Nat
  | .knowAction => actionProofBytes
  | .knowPreimage => actionProofBytes
  | _ => proofFieldBytes

/-- Exact wire envelope / checker-input length per node payload kind:
    1 = coin v2, 2 = coin v1, 3 = policy reveal, 4 = policy action,
    5 = preimage checker input, 6 = data reveal/revoke,
    7 = 1-reveal bundle, 8 = 1-binding public root. -/
def envelopeExpectedLen : Nat → Nat
  | 1 => revealV2EnvelopeBytes
  | 2 => revealV1EnvelopeBytes
  | 3 => policyRevealEnvelopeBytes
  | 4 => actionEnvelopeBytes
  | 5 => preimageInputBytes
  | 6 => dataRevealEnvelopeBytes
  | 7 => 1 + bundleFixedBytes + bundleBodyBytes
  | 8 => 1 + publicRootFixedBytes + publicTxBytes
  | _ => 0

theorem statementWidthsExact :
    chainParamsBytes = 8 + 2 + 32 ∧
    coinRevealBytes = 32 + 32 + 32 + revealNoteBytes + 20 + 32 + 32 + 32 ∧
    coinRevealV2Bytes = 32 + 32 + 32 + noteBytes + 20 + 32 + 32 + remainderTagBytes ∧
    dataRevealBytes = 1 + 6 * 32 ∧
    holdContextBytes = 2 + 5 * 32 ∧
    policyRevealBytes = 3 * 32 + 2 * 32 + 20 + 5 * 32 + noteBytes ∧
    actionStatementBytes = 20 + 32 + 8 + 4 * 32 + 8 + 32 ∧
    preimageStatementBytes = 20 + 32 + preimageContextBytes ∧
    rootKeyBytes = 4 * rootKeyWords ∧
    rootBindingBytes = 8 + 2 + 1 ∧
    revealV2EnvelopeBytes = 1 + 190 + proofFieldBytes + noteBytes + remainderTagBytes ∧
    revealV1EnvelopeBytes = 1 + 190 + proofFieldBytes + revealNoteBytes ∧
    dataRevealEnvelopeBytes = 1 + 190 + proofFieldBytes + revealNoteBytes ∧
    policyRevealEnvelopeBytes = 1 + 350 + proofFieldBytes + noteBytes ∧
    actionEnvelopeBytes = 1 + 124 + actionCalldataBytes + actionProofBytes ∧
    preimageInputBytes = 1 + 32 + preimageContextBytes + actionProofBytes := by
  decide

theorem ffiPrecheckNullRejects (ep : EntryPoint) (p1 p2 p3 : Bool) (l1 l2 l3 : Nat)
    (h : p1 = false ∨ p2 = false ∨ p3 = false) :
    ffiPrecheck ep p1 p2 p3 l1 l2 l3 = some statusBadArgument := by
  unfold ffiPrecheck
  rcases h with rfl | rfl | rfl <;> simp

theorem ffiPrecheckSound (ep : EntryPoint) (p1 p2 p3 : Bool) (l1 l2 l3 : Nat) :
    ffiPrecheck ep p1 p2 p3 l1 l2 l3 = none ↔
      p1 = true ∧ p2 = true ∧ p3 = true ∧
      l1 = arg1Expected ep ∧ arg2LenOk ep l2 = true ∧ proofLenOk ep l3 = true := by
  unfold ffiPrecheck
  cases p1 <;> cases p2 <;> cases p3
  case true.true.true =>
    simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bne_iff_ne, ne_eq, true_and]
    by_cases hl1 : l1 = arg1Expected ep
    · simp only [hl1, not_true_eq_false, ↓reduceIte, true_and]
      cases ep with
      | bundleRoot =>
        by_cases hle : l2 ≤ rootBindingBytes
        · simp only [hle, ↓reduceIte, reduceCtorEq, false_iff, not_and]
          intro hroot _
          simp only [arg2LenOk, rootInputsLenOk, decide_eq_true_eq] at hroot
          omega
        · simp only [hle, ↓reduceIte]
          cases h3 : proofLenOk .bundleRoot l3 <;> cases h2 : arg2LenOk .bundleRoot l2 <;> simp
      | publicRoot =>
        by_cases hle : l2 ≤ rootBindingBytes
        · simp only [hle, ↓reduceIte, reduceCtorEq, false_iff, not_and]
          intro hroot _
          simp only [arg2LenOk, rootInputsLenOk, decide_eq_true_eq] at hroot
          omega
        · simp only [hle, ↓reduceIte]
          cases h3 : proofLenOk .publicRoot l3 <;> cases h2 : arg2LenOk .publicRoot l2 <;> simp
      | _ =>
        cases h2 : arg2LenOk _ l2 <;> cases h3 : proofLenOk _ l3 <;> simp
    · simp [hl1]
  all_goals simp

theorem proofCeilingAtMostMax (ep : EntryPoint) : proofCeiling ep ≤ proofMaxBytes := by
  cases ep <;> decide

theorem ffiPrecheckProofBounded (ep : EntryPoint) (p1 p2 p3 : Bool) (l1 l2 l3 : Nat)
    (h : ffiPrecheck ep p1 p2 p3 l1 l2 l3 = none) :
    0 < l3 ∧ l3 ≤ proofCeiling ep ∧ l3 ≤ proofMaxBytes := by
  have hok := (ffiPrecheckSound ep p1 p2 p3 l1 l2 l3).mp h
  have hlen := hok.2.2.2.2.2
  have hmax := proofCeilingAtMostMax ep
  cases ep
  case bundleRoot =>
    simp only [proofLenOk, decide_eq_true_eq] at hlen
    subst hlen
    exact ⟨by decide, by decide, by decide⟩
  case publicRoot =>
    simp only [proofLenOk, decide_eq_true_eq] at hlen
    subst hlen
    exact ⟨by decide, by decide, by decide⟩
  all_goals
    simp only [proofLenOk, decide_eq_true_eq] at hlen
    exact ⟨hlen.1, hlen.2, Nat.le_trans hlen.2 hmax⟩

theorem emptyProofRejected (ep : EntryPoint) (p1 p2 p3 : Bool) (l1 l2 : Nat) :
    ffiPrecheck ep p1 p2 p3 l1 l2 0 ≠ none := by
  intro h
  have hb := ffiPrecheckProofBounded ep p1 p2 p3 l1 l2 0 h
  exact Nat.lt_irrefl 0 hb.1

theorem oversizedProofRejected (ep : EntryPoint) (p1 p2 p3 : Bool) (l1 l2 l3 : Nat)
    (hover : proofCeiling ep < l3) :
    ffiPrecheck ep p1 p2 p3 l1 l2 l3 ≠ none := by
  intro h
  have hb := ffiPrecheckProofBounded ep p1 p2 p3 l1 l2 l3 h
  exact Nat.not_lt_of_ge hb.2.1 hover

theorem nodeProofFieldsFitFfi (ep : EntryPoint) :
    proofLenOk ep (nodeProofFieldLen ep) = true ∧
    nodeProofFieldLen ep ≤ proofCeiling ep ∧
    proofCeiling ep ≤ proofMaxBytes := by
  cases ep <;> decide

/-- Structural header bounds checked by `decode_root_key` in `proofs/src/ffi.rs`
    before constructing tables or lookups. -/
structure RootKeyParams where
  pathWord : Nat
  logBlowup : Nat
  numQueries : Nat
  tableLanes : List Nat
  digestWords : List Nat
deriving DecidableEq

/-- Lane ceiling for each of the five recursion tables: Wires and Arith up to
    `maxKeyLanes` (64), Perm/Bits/Pack fixed at 1. -/
def tableLaneCap (idx : Nat) : Nat :=
  if idx < 2 then maxKeyLanes else 1

def lanesBounded (lanes : List Nat) : Bool :=
  lanes.length == 5 &&
  (lanes.zipIdx.all fun (l, i) => decide (0 < l ∧ l ≤ tableLaneCap i))

def rootKeyHeaderOk (expectedPath : Nat) (p : RootKeyParams) : Bool :=
  decide (p.pathWord = expectedPath) &&
  decide (1 ≤ p.logBlowup ∧ p.logBlowup ≤ maxKeyLogBlowup) &&
  decide (1 ≤ p.numQueries ∧ p.numQueries ≤ maxKeyQueries) &&
  lanesBounded p.tableLanes &&
  decide (p.digestWords.length = 18) &&
  p.digestWords.all (fun w => decide (w < babyBearOrder))

theorem rootKeyParamsBounded (expectedPath : Nat) (p : RootKeyParams)
    (h : rootKeyHeaderOk expectedPath p = true) :
    p.pathWord = expectedPath ∧
    1 ≤ p.logBlowup ∧ p.logBlowup ≤ maxKeyLogBlowup ∧
    1 ≤ p.numQueries ∧ p.numQueries ≤ maxKeyQueries ∧
    p.tableLanes.length = 5 ∧
    p.digestWords.length = 18 ∧
    (∀ w ∈ p.digestWords, w < babyBearOrder) := by
  unfold rootKeyHeaderOk lanesBounded at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hp, hb⟩, hq⟩, ⟨htlen, _⟩⟩, hdlen⟩, hdw⟩ := h
  exact ⟨hp, hb.1, hb.2, hq.1, hq.2, htlen, hdlen, hdw⟩

/-!
## Bounded `postcard` deserialization (`proofs/src/bounded.rs`)

Models `DeserializeBudget`, `BudgetState`, `GuardDeserializer`, `GuardSeq`,
`GuardMap`, `take_bounded`, `decode_exact`, and `decode_zero_padded`.
-/

/-- Structural ceilings enforced during untrusted proof deserialization. -/
structure Budget where
  maxSeqs : Nat
  maxSeqLen : Nat
  maxElems : Nat
  maxDepth : Nat
deriving DecidableEq

def starkBudget : Budget :=
  ⟨starkMaxSeqs, starkMaxSeqLen, starkMaxElems, starkMaxDepth⟩

def layerBudget : Budget :=
  ⟨layerMaxSeqs, layerMaxSeqLen, layerMaxElems, layerMaxDepth⟩

/-- Live accounting state of `BudgetState` plus active sequence counters and
    cumulative resource tallies (`seqsUsed`, `elemsUsed`, `peakDepth`,
    `maxSeqSeen`). -/
structure BudgetState where
  remainingSeqs : Nat
  remainingElems : Nat
  depth : Nat
  seqsUsed : Nat
  elemsUsed : Nat
  peakDepth : Nat
  maxSeqSeen : Nat
  seqStack : List Nat
deriving DecidableEq

def initBudget (b : Budget) : BudgetState :=
  ⟨b.maxSeqs, b.maxElems, 0, 0, 0, 0, 0, []⟩

/-- Single guarded deserialization event in `proofs/src/bounded.rs`. -/
inductive DecodeOp where
  | enterContainer
  | leaveContainer
  | beginSeq (hint : Option Nat)
  | nextElem
  | endSeq
deriving DecidableEq

/-- Transition function matching `BudgetState::{enter, leave, charge_seq, charge_elem}`. -/
def decodeStep (b : Budget) (s : BudgetState) : DecodeOp → Option BudgetState
  | .enterContainer =>
    if s.depth ≥ b.maxDepth then none
    else
      let d := s.depth + 1
      some { s with depth := d, peakDepth := max s.peakDepth d }
  | .leaveContainer =>
    some { s with depth := s.depth - 1 }
  | .beginSeq hint =>
    if s.remainingSeqs = 0 then none
    else
      let hintBad := match hint with
        | none => false
        | some len => decide (b.maxSeqLen < len ∨ s.remainingElems < len)
      if hintBad then none
      else if s.depth ≥ b.maxDepth then none
      else
        let d := s.depth + 1
        some {
          s with
          remainingSeqs := s.remainingSeqs - 1
          seqsUsed := s.seqsUsed + 1
          depth := d
          peakDepth := max s.peakDepth d
          seqStack := 0 :: s.seqStack
        }
  | .nextElem =>
    match s.seqStack with
    | [] => none
    | c :: rest =>
      if c ≥ b.maxSeqLen ∨ s.remainingElems = 0 then none
      else
        let c' := c + 1
        some {
          s with
          remainingElems := s.remainingElems - 1
          elemsUsed := s.elemsUsed + 1
          maxSeqSeen := max s.maxSeqSeen c'
          seqStack := c' :: rest
        }
  | .endSeq =>
    match s.seqStack with
    | [] => none
    | _ :: rest =>
      some { s with depth := s.depth - 1, seqStack := rest }

/-- Execute a sequence of guarded deserialization operations. -/
def runDecode (b : Budget) : BudgetState → List DecodeOp → Option BudgetState
  | s, [] => some s
  | s, op :: ops =>
    match decodeStep b s op with
    | none => none
    | some s' => runDecode b s' ops

/-- Clamped `size_hint` exposed by `GuardSeq::size_hint` and `GuardMap::size_hint`. -/
def clampedSizeHint (b : Budget) (s : BudgetState) (hint : Nat) : Nat :=
  min (min hint b.maxSeqLen) s.remainingElems

/-- Resource-conservation and ceiling invariant maintained across every step. -/
def BudgetInv (b : Budget) (s : BudgetState) : Prop :=
  s.seqsUsed + s.remainingSeqs = b.maxSeqs ∧
  s.elemsUsed + s.remainingElems = b.maxElems ∧
  s.depth ≤ b.maxDepth ∧
  s.peakDepth ≤ b.maxDepth ∧
  s.maxSeqSeen ≤ b.maxSeqLen ∧
  ∀ c ∈ s.seqStack, c ≤ b.maxSeqLen

theorem initBudgetInv (b : Budget) : BudgetInv b (initBudget b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [initBudget]
  · simp [initBudget]
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · intro c hc
    cases hc

theorem decodeStepPreservesInv (b : Budget) (s s' : BudgetState) (op : DecodeOp)
    (hinv : BudgetInv b s) (hstep : decodeStep b s op = some s') :
    BudgetInv b s' := by
  obtain ⟨hseqs, helems, hdep, hpeak, hmax, hstack⟩ := hinv
  cases op with
  | enterContainer =>
    simp only [decodeStep] at hstep
    by_cases hge : s.depth ≥ b.maxDepth
    · simp [hge] at hstep
    · simp only [hge, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      refine ⟨hseqs, helems, ?_, ?_, hmax, hstack⟩
      · dsimp only; omega
      · dsimp only; exact Nat.max_le.mpr ⟨hpeak, by omega⟩
  | leaveContainer =>
    simp only [decodeStep, Option.some.injEq] at hstep
    subst hstep
    refine ⟨hseqs, helems, ?_, hpeak, hmax, hstack⟩
    dsimp only; omega
  | beginSeq hint =>
    simp only [decodeStep] at hstep
    by_cases hzero : s.remainingSeqs = 0
    · simp [hzero] at hstep
    · simp only [hzero, ↓reduceIte] at hstep
      cases hint with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hge : s.depth ≥ b.maxDepth
        · simp [hge] at hstep
        · simp only [hge, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          refine ⟨?_, helems, ?_, ?_, hmax, ?_⟩
          · dsimp only; omega
          · dsimp only; omega
          · dsimp only; exact Nat.max_le.mpr ⟨hpeak, by omega⟩
          · intro c hc
            dsimp only at hc
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hmem
            · exact Nat.zero_le _
            · exact hstack c hmem
      | some len =>
        by_cases hlen : b.maxSeqLen < len ∨ s.remainingElems < len
        · simp [hlen] at hstep
        · simp only [decide_eq_true_eq, hlen, ↓reduceIte] at hstep
          by_cases hge : s.depth ≥ b.maxDepth
          · simp [hge] at hstep
          · simp only [hge, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            refine ⟨?_, helems, ?_, ?_, hmax, ?_⟩
            · dsimp only; omega
            · dsimp only; omega
            · dsimp only; exact Nat.max_le.mpr ⟨hpeak, by omega⟩
            · intro c hc
              dsimp only at hc
              simp only [List.mem_cons] at hc
              rcases hc with rfl | hmem
              · exact Nat.zero_le _
              · exact hstack c hmem
  | nextElem =>
    simp only [decodeStep] at hstep
    cases hst : s.seqStack with
    | nil => simp [hst] at hstep
    | cons c rest =>
      simp only [hst] at hstep
      by_cases hbad : c ≥ b.maxSeqLen ∨ s.remainingElems = 0
      · simp [hbad] at hstep
      · simp only [hbad, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        have hc : c < b.maxSeqLen := by omega
        have hrem : 0 < s.remainingElems := by omega
        refine ⟨hseqs, ?_, hdep, hpeak, ?_, ?_⟩
        · dsimp only; omega
        · dsimp only; exact Nat.max_le.mpr ⟨hmax, by omega⟩
        · intro x hx
          dsimp only at hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hmem
          · omega
          · exact hstack x (by rw [hst]; exact List.mem_cons_of_mem c hmem)
  | endSeq =>
    simp only [decodeStep] at hstep
    cases hst : s.seqStack with
    | nil => simp [hst] at hstep
    | cons c rest =>
      simp only [hst, Option.some.injEq] at hstep
      subst hstep
      refine ⟨hseqs, helems, ?_, hpeak, hmax, ?_⟩
      · dsimp only; omega
      · intro x hx
        dsimp only at hx
        exact hstack x (by rw [hst]; exact List.mem_cons_of_mem c hx)

theorem runDecodePreservesInv (b : Budget) (ops : List DecodeOp) :
    ∀ s s', BudgetInv b s → runDecode b s ops = some s' → BudgetInv b s' := by
  induction ops with
  | nil =>
    intro s s' hinv hrun
    simp only [runDecode, Option.some.injEq] at hrun
    subst hrun
    exact hinv
  | cons op rest ih =>
    intro s s' hinv hrun
    simp only [runDecode] at hrun
    cases hstep : decodeStep b s op with
    | none => simp [hstep] at hrun
    | some mid =>
      simp only [hstep] at hrun
      exact ih mid s' (decodeStepPreservesInv b s mid op hinv hstep) hrun

theorem boundedDecodeCeilings (b : Budget) (ops : List DecodeOp) (s' : BudgetState)
    (hrun : runDecode b (initBudget b) ops = some s') :
    s'.seqsUsed ≤ b.maxSeqs ∧
    s'.elemsUsed ≤ b.maxElems ∧
    s'.maxSeqSeen ≤ b.maxSeqLen ∧
    s'.peakDepth ≤ b.maxDepth := by
  have hinv := runDecodePreservesInv b ops (initBudget b) s' (initBudgetInv b) hrun
  obtain ⟨hseqs, helems, _, hpeak, hmax, _⟩ := hinv
  exact ⟨by omega, by omega, hmax, hpeak⟩

theorem hintOverCapRejectedBeforeAlloc (b : Budget) (s : BudgetState) (hint : Nat)
    (hover : b.maxSeqLen < hint ∨ s.remainingElems < hint) :
    decodeStep b s (.beginSeq (some hint)) = none := by
  unfold decodeStep
  by_cases hz : s.remainingSeqs = 0
  · simp [hz]
  · simp [hz, hover]

theorem seqFloodRejected (b : Budget) (s : BudgetState) (hint : Option Nat)
    (hzero : s.remainingSeqs = 0) :
    decodeStep b s (.beginSeq hint) = none := by
  simp [decodeStep, hzero]

theorem depthOverflowRejected (b : Budget) (s : BudgetState) (hdeep : s.depth ≥ b.maxDepth) :
    decodeStep b s .enterContainer = none ∧
    ∀ hint, decodeStep b s (.beginSeq hint) = none := by
  constructor
  · simp [decodeStep, hdeep]
  · intro hint
    unfold decodeStep
    by_cases hz : s.remainingSeqs = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      cases hint with
      | none => simp [hdeep]
      | some len =>
        by_cases hlen : b.maxSeqLen < len ∨ s.remainingElems < len
        · simp [hlen]
        · simp [hlen, hdeep]

theorem clampedHintSafe (b : Budget) (s : BudgetState) (hint : Nat) (hinv : BudgetInv b s) :
    clampedSizeHint b s hint ≤ b.maxSeqLen ∧
    clampedSizeHint b s hint ≤ s.remainingElems ∧
    s.elemsUsed + clampedSizeHint b s hint ≤ b.maxElems := by
  obtain ⟨_, helems, _, _, _, _⟩ := hinv
  unfold clampedSizeHint
  have h1 : min (min hint b.maxSeqLen) s.remainingElems ≤ min hint b.maxSeqLen := Nat.min_le_left _ _
  have h2 : min hint b.maxSeqLen ≤ b.maxSeqLen := Nat.min_le_right _ _
  have h3 : min (min hint b.maxSeqLen) s.remainingElems ≤ s.remainingElems := Nat.min_le_right _ _
  exact ⟨Nat.le_trans h1 h2, h3, by omega⟩

/-- Canonical encoding + trailing-byte framing checks from `take_bounded`,
    `decode_exact`, and `decode_zero_padded` in `proofs/src/bounded.rs`. -/
def decodeExactOk (consumed reencoded rest : List Nat) : Bool :=
  decide (reencoded = consumed) && rest.isEmpty

def decodeZeroPaddedOk (consumed reencoded rest : List Nat) : Bool :=
  decide (reencoded = consumed) && rest.all (· == 0)

theorem nonCanonicalRejected (consumed reencoded rest : List Nat) (hne : reencoded ≠ consumed) :
    decodeExactOk consumed reencoded rest = false ∧
    decodeZeroPaddedOk consumed reencoded rest = false := by
  simp [decodeExactOk, decodeZeroPaddedOk, hne]

theorem trailingNonZeroRejected (consumed reencoded rest : List Nat)
    (hbad : ∃ x ∈ rest, x ≠ 0) :
    decodeZeroPaddedOk consumed reencoded rest = false := by
  unfold decodeZeroPaddedOk
  obtain ⟨x, hx, hne⟩ := hbad
  cases hall : rest.all (· == 0)
  · simp
  · have h0 := List.all_eq_true.mp hall x hx
    exact False.elim (hne (beq_iff_eq.mp h0))

theorem trailingAnyRejectedExact (consumed reencoded rest : List Nat) (hne : rest ≠ []) :
    decodeExactOk consumed reencoded rest = false := by
  cases rest with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => simp [decodeExactOk]

private theorem allZeroEqReplicate : ∀ (xs : List Nat),
    xs.all (· == 0) = true → xs = List.replicate xs.length 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hrest⟩ := h
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (0 :: ·) (allZeroEqReplicate xs hrest)

/-- A canonical proof encoding `enc` has a unique zero-padded framing of any
    fixed width `buf.length`. -/
theorem zeroPaddedUnique (enc buf : List Nat)
    (hpref : buf.take enc.length = enc)
    (hpad : (buf.drop enc.length).all (· == 0) = true) :
    buf = enc ++ List.replicate (buf.length - enc.length) 0 := by
  have hdrop := allZeroEqReplicate (buf.drop enc.length) hpad
  rw [List.length_drop] at hdrop
  calc buf = buf.take enc.length ++ buf.drop enc.length := (List.take_append_drop enc.length buf).symm
    _ = enc ++ List.replicate (buf.length - enc.length) 0 := by rw [hpref, hdrop]

end Ghost.FfiBounds

#print axioms Ghost.FfiBounds.statementWidthsExact
#print axioms Ghost.FfiBounds.ffiPrecheckNullRejects
#print axioms Ghost.FfiBounds.ffiPrecheckSound
#print axioms Ghost.FfiBounds.proofCeilingAtMostMax
#print axioms Ghost.FfiBounds.ffiPrecheckProofBounded
#print axioms Ghost.FfiBounds.emptyProofRejected
#print axioms Ghost.FfiBounds.oversizedProofRejected
#print axioms Ghost.FfiBounds.nodeProofFieldsFitFfi
#print axioms Ghost.FfiBounds.rootKeyParamsBounded
#print axioms Ghost.FfiBounds.initBudgetInv
#print axioms Ghost.FfiBounds.decodeStepPreservesInv
#print axioms Ghost.FfiBounds.runDecodePreservesInv
#print axioms Ghost.FfiBounds.boundedDecodeCeilings
#print axioms Ghost.FfiBounds.hintOverCapRejectedBeforeAlloc
#print axioms Ghost.FfiBounds.seqFloodRejected
#print axioms Ghost.FfiBounds.depthOverflowRejected
#print axioms Ghost.FfiBounds.clampedHintSafe
#print axioms Ghost.FfiBounds.nonCanonicalRejected
#print axioms Ghost.FfiBounds.trailingNonZeroRejected
#print axioms Ghost.FfiBounds.trailingAnyRejectedExact
#print axioms Ghost.FfiBounds.zeroPaddedUnique
