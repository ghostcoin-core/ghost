import RandomXLayout

namespace Ghost.RandomX

/-- Model of `ghostrules.SealTarget`: `none` for zero difficulty, else `maxUint256 / d`. -/
def sealTarget (difficulty : Nat) : Option Nat :=
  if difficulty = 0 then none else some (maxUint256 / difficulty)

/-- Model of `ghostrules.SealValid`: rejects zero difficulty, else checks `sealVal ≤ target`. -/
def sealValid (sealVal difficulty : Nat) : Bool :=
  match sealTarget difficulty with
  | none => false
  | some t => decide (sealVal ≤ t)

/-- 40-byte big-endian seal input `sealHash || nonce` (`consensus/randomx/consensus.go`). -/
def sealInputValue (sealHash nonce : Nat) : Nat :=
  sealHash * 2 ^ 64 + nonce

inductive TimestampResult where
  | ok
  | overflow
  | notAfterParent
  | future
  deriving DecidableEq, Repr

/-- Exact model of `(Params).CheckTimestamp` (`consensus/ghostrules/timestamp.go`). -/
def checkTimestamp (drift parentTime time now : Nat) : TimestampResult :=
  if time ≥ maxTimestamp then .overflow
  else if time ≤ parentTime then .notAfterParent
  else if time > drift ∧ time - drift > now then .future
  else .ok

/-- Model of `(*RandomX).sealDelay` in seconds (`consensus/randomx/sealer.go`). -/
def sealDelaySeconds (drift time now : Nat) : Nat :=
  if time ≤ drift ∨ time - drift ≤ now then 0
  else min (time - drift - now) 60

/-- Absolute difference between parent and child gas limits (`consensus/misc/gaslimit.go`). -/
def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

/-- Exact model of `misc.VerifyGaslimit` (`consensus/misc/gaslimit.go`). -/
def verifyGasLimitStep (parentGasLimit headerGasLimit : Nat) : Bool :=
  decide (absDiff parentGasLimit headerGasLimit < parentGasLimit / gasLimitBoundDivisor ∧
          headerGasLimit ≥ minGasLimit)

/-- Exact model of `(*RandomX).VerifyUncles` (`consensus/randomx/consensus.go`). -/
def verifyUncles (uncleCount : Nat) : Bool :=
  decide (uncleCount = 0)

/-- Consensus-checked fields of `types.Header` (`core/types/header_ghost.go`, `consensus.go`). -/
structure Header where
  parentHash       : Nat
  uncleHash        : Nat
  difficulty       : Nat
  number           : Nat
  gasLimit         : Nat
  gasUsed          : Nat
  time             : Nat
  extraLen         : Nat
  mixDigest        : Nat
  baseFee          : Option Nat
  withdrawalsHash  : Option Nat
  blobGasUsed      : Option Nat
  excessBlobGas    : Option Nat
  parentBeaconRoot : Option Nat
  coinTreeRoot     : Option Nat
  dataTreeRoot     : Option Nat
  dataMarkerRoot   : Option Nat
  coinLookupRoot   : Option Nat
  dataLookupRoot   : Option Nat
  coinMarkerRoot   : Option Nat
  lookupDigest     : Option Nat
  deriving DecidableEq, Repr

def Header.lookupFields (h : Header) : List (Option Nat) :=
  [h.coinLookupRoot, h.dataLookupRoot, h.coinMarkerRoot, h.lookupDigest]

def Header.ghostFields (h : Header) : List (Option Nat) :=
  [h.coinTreeRoot, h.dataTreeRoot, h.dataMarkerRoot,
   h.coinLookupRoot, h.dataLookupRoot, h.coinMarkerRoot, h.lookupDigest]

def Header.hasDisabledField (h : Header) : Bool :=
  h.withdrawalsHash.isSome || h.blobGasUsed.isSome ||
  h.excessBlobGas.isSome || h.parentBeaconRoot.isSome

inductive GhostLayoutResult where
  | base
  | tree19
  | ghost23
  | lookupNoRoots
  | partialTreeRoots
  | partialLookup
  | treeRootsNoFee
  | forbiddenField
  deriving DecidableEq, Repr

/-- Exact model of `(*Header).ghostLayout` (`core/types/header_ghost.go`). -/
def ghostLayout (h : Header) : GhostLayoutResult :=
  let coin := h.coinTreeRoot.isSome
  let data := h.dataTreeRoot.isSome
  let marker := h.dataMarkerRoot.isSome
  let lookups := (h.lookupFields.filter Option.isSome).length
  if !coin && !data && !marker && lookups == 0 then .base
  else if !coin && !data && !marker then .lookupNoRoots
  else if !coin || !data || !marker then .partialTreeRoots
  else if lookups != 0 && lookups != 4 then .partialLookup
  else if h.baseFee.isNone then .treeRootsNoFee
  else if h.hasDisabledField then .forbiddenField
  else if lookups == 0 then .tree19
  else .ghost23

inductive TreeFieldResult where
  | ok
  | unsupported
  | missing
  deriving DecidableEq, Repr

/-- Exact model of `checkTreeRootFields` (`consensus/randomx/consensus.go`). -/
def checkTreeRootFields (london : Bool) (h : Header) : TreeFieldResult :=
  if !london then
    if h.ghostFields.any Option.isSome then .unsupported else .ok
  else
    if h.ghostFields.all Option.isSome then .ok else .missing

inductive VerifyResult where
  | ok
  | invalidNumber
  | unknownAncestor
  | extraTooLong
  | timestampOverflow
  | timestampNotAfterParent
  | futureBlock
  | invalidDifficulty
  | gasLimitAboveMax
  | gasLimitBelowMin
  | invalidGasUsed
  | invalidGasStep
  | invalidBaseFee
  | unsupportedField
  | missingTreeRoot
  | invalidUncleHash
  | invalidMixDigest
  | invalidPoW
  deriving DecidableEq, Repr

/-- Chain and clock context supplied to `verifyHeader` (`consensus/randomx/consensus.go`). -/
structure VerifyContext where
  parentHash         : Nat
  now                : Nat
  futureDrift        : Nat
  expectedDifficulty : Nat
  london             : Bool
  parentLondon       : Bool
  expectedBaseFee    : Nat
  emptyUncleHash     : Nat
  deriving DecidableEq, Repr

/-- Effective parent gas limit used by `VerifyEIP1559Header` vs pre-London `VerifyGaslimit`. -/
def effectiveParentGasLimit (ctx : VerifyContext) (parentGasLimit : Nat) : Nat :=
  if ctx.london && !ctx.parentLondon then parentGasLimit * elasticityMultiplier
  else parentGasLimit

/-- Exact step-by-step model of `(*RandomX).verifyHeader` (`consensus/randomx/consensus.go`). -/
def verifyHeader (ctx : VerifyContext) (parent header : Header) (checkSeal : Bool) (sealVal : Nat) : VerifyResult :=
  if header.number != parent.number + 1 then .invalidNumber
  else if header.parentHash != ctx.parentHash then .unknownAncestor
  else if header.extraLen > maxExtraDataSize then .extraTooLong
  else match checkTimestamp ctx.futureDrift parent.time header.time ctx.now with
  | .overflow => .timestampOverflow
  | .notAfterParent => .timestampNotAfterParent
  | .future => .futureBlock
  | .ok =>
    if header.difficulty != ctx.expectedDifficulty then .invalidDifficulty
    else if header.gasLimit > maxBlockGasLimit then .gasLimitAboveMax
    else if header.gasLimit < minBlockGasLimit then .gasLimitBelowMin
    else if header.gasUsed > header.gasLimit then .invalidGasUsed
    else if !ctx.london then
      if header.baseFee.isSome then .invalidBaseFee
      else if !verifyGasLimitStep parent.gasLimit header.gasLimit then .invalidGasStep
      else if header.hasDisabledField then .unsupportedField
      else match checkTreeRootFields false header with
      | .unsupported => .unsupportedField
      | .missing => .missingTreeRoot
      | .ok =>
        if header.uncleHash != ctx.emptyUncleHash then .invalidUncleHash
        else if header.mixDigest != 0 then .invalidMixDigest
        else if !checkSeal then .ok
        else if header.difficulty == 0 then .invalidDifficulty
        else if !sealValid sealVal header.difficulty then .invalidPoW
        else .ok
    else
      if !verifyGasLimitStep (effectiveParentGasLimit ctx parent.gasLimit) header.gasLimit then .invalidGasStep
      else if header.baseFee != some ctx.expectedBaseFee then .invalidBaseFee
      else if header.hasDisabledField then .unsupportedField
      else match checkTreeRootFields true header with
      | .unsupported => .unsupportedField
      | .missing => .missingTreeRoot
      | .ok =>
        if header.uncleHash != ctx.emptyUncleHash then .invalidUncleHash
        else if header.mixDigest != 0 then .invalidMixDigest
        else if !checkSeal then .ok
        else if header.difficulty == 0 then .invalidDifficulty
        else if !sealValid sealVal header.difficulty then .invalidPoW
        else .ok

/-- Compact observation row emitted by `record_test.go`. -/
structure ObservedHeaderRow where
  number      : Nat
  parentMatch : Bool
  extraLen    : Nat
  time        : Nat
  difficulty  : Nat
  gasLimit    : Nat
  gasUsed     : Nat
  hasBaseFee  : Bool
  baseFee     : Nat
  hasDisabled : Bool
  ghostCount  : Nat
  uncleEmpty  : Bool
  mixZero     : Bool
  observed    : VerifyResult
  deriving DecidableEq, Repr

/-- Reconstruct a `Header` matching the fields of an `ObservedHeaderRow`. -/
def ObservedHeaderRow.toHeader (r : ObservedHeaderRow) : Header :=
  let opt (n : Nat) : Option Nat := if n < r.ghostCount then some (n + 1) else none
  { parentHash       := if r.parentMatch then 1 else 2
    uncleHash        := if r.uncleEmpty then 10 else 11
    difficulty       := r.difficulty
    number           := r.number
    gasLimit         := r.gasLimit
    gasUsed          := r.gasUsed
    time             := r.time
    extraLen         := r.extraLen
    mixDigest        := if r.mixZero then 0 else 1
    baseFee          := if r.hasBaseFee then some r.baseFee else none
    withdrawalsHash  := if r.hasDisabled then some 99 else none
    blobGasUsed      := none
    excessBlobGas    := none
    parentBeaconRoot := none
    coinTreeRoot     := opt 0
    dataTreeRoot     := opt 1
    dataMarkerRoot   := opt 2
    coinLookupRoot   := opt 3
    dataLookupRoot   := opt 4
    coinMarkerRoot   := opt 5
    lookupDigest     := opt 6 }

-- PoW seal theorems

theorem sealValid_zero_difficulty (h : Nat) :
    sealValid h 0 = false := by
  simp [sealValid, sealTarget]

theorem sealValid_iff_le_target (h d : Nat) :
    sealValid h d = true ↔ 0 < d ∧ h ≤ maxUint256 / d := by
  by_cases hd : d = 0
  · subst hd
    simp [sealValid, sealTarget]
  · have hpos : 0 < d := Nat.pos_of_ne_zero hd
    simp [sealValid, sealTarget, hd, hpos]

theorem sealValid_iff_mul_lt {h d : Nat} (hd : 0 < d) :
    sealValid h d = true ↔ h * d < 2 ^ 256 := by
  rw [sealValid_iff_le_target]
  constructor
  · rintro ⟨_, hle⟩
    have hmul : h * d ≤ maxUint256 := (Nat.le_div_iff_mul_le hd).mp hle
    have hmax : maxUint256 + 1 = 2 ^ 256 := by decide
    omega
  · intro hlt
    refine ⟨hd, ?_⟩
    rw [Nat.le_div_iff_mul_le hd]
    have hmax : maxUint256 + 1 = 2 ^ 256 := by decide
    omega

theorem sealValid_reject_above_target {h d : Nat} (hgt : maxUint256 / d < h) :
    sealValid h d = false := by
  cases hv : sealValid h d
  · rfl
  · have ⟨_, hle⟩ := (sealValid_iff_le_target h d).mp hv
    omega

theorem sealValid_mono_difficulty {h d₁ d₂ : Nat} (hd₁ : 0 < d₁) (hle : d₁ ≤ d₂)
    (hok : sealValid h d₂ = true) :
    sealValid h d₁ = true := by
  have hd₂ : 0 < d₂ := Nat.lt_of_lt_of_le hd₁ hle
  rw [sealValid_iff_mul_lt hd₂] at hok
  rw [sealValid_iff_mul_lt hd₁]
  have hmul : h * d₁ ≤ h * d₂ := Nat.mul_le_mul_left h hle
  omega

theorem sealValid_diff_one {h : Nat} (hle : h ≤ maxUint256) :
    sealValid h 1 = true := by
  rw [sealValid_iff_le_target]
  exact ⟨Nat.zero_lt_one, by simpa using hle⟩

theorem sealInput_injective {h₁ h₂ n₁ n₂ : Nat} (hn₁ : n₁ < 2 ^ 64) (hn₂ : n₂ < 2 ^ 64)
    (heq : sealInputValue h₁ n₁ = sealInputValue h₂ n₂) :
    h₁ = h₂ ∧ n₁ = n₂ := by
  unfold sealInputValue at heq
  have hpow : 0 < 2 ^ 64 := by decide
  have h1 : (h₁ * 2 ^ 64 + n₁) % 2 ^ 64 = n₁ := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hn₁]
  have h2 : (h₂ * 2 ^ 64 + n₂) % 2 ^ 64 = n₂ := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hn₂]
  have hn : n₁ = n₂ := by rw [← h1, heq, h2]
  subst hn
  have hh : h₁ * 2 ^ 64 = h₂ * 2 ^ 64 := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hpow hh, rfl⟩

-- Timestamp and sealer delay theorems

theorem checkTimestamp_ok_iff (drift parentTime time now : Nat) :
    checkTimestamp drift parentTime time now = .ok ↔
      parentTime < time ∧ time < maxTimestamp ∧ time ≤ now + drift := by
  unfold checkTimestamp
  split
  · simp; omega
  · split
    · simp; omega
    · split <;> simp <;> omega

theorem sealDelay_zero_iff (drift time now : Nat) :
    sealDelaySeconds drift time now = 0 ↔ time ≤ now + drift := by
  unfold sealDelaySeconds
  split
  · rename_i h
    simp only [true_iff]
    omega
  · rename_i h
    have hgt : 0 < time - drift - now := by omega
    have hpos : 0 < min (time - drift - now) 60 := by omega
    omega

theorem sealDelay_matches_future_drift (drift time now : Nat) :
    sealDelaySeconds drift time now = 0 ↔ ¬(time > drift ∧ time - drift > now) := by
  rw [sealDelay_zero_iff]
  omega

-- Gas limit theorems

theorem minBlockGasLimit_ge_minGasLimit {g : Nat} (h : minBlockGasLimit ≤ g) :
    minGasLimit ≤ g := by
  have hc : minGasLimit ≤ minBlockGasLimit := by decide
  omega

theorem verifyGasLimitStep_iff (parentGas headerGas : Nat) :
    verifyGasLimitStep parentGas headerGas = true ↔
      absDiff parentGas headerGas < parentGas / gasLimitBoundDivisor ∧ headerGas ≥ minGasLimit := by
  simp [verifyGasLimitStep]

theorem gasLimit_signed_safe {p g : Nat} (hp : p ≤ maxBlockGasLimit) (hg : g ≤ maxBlockGasLimit) :
    p < maxTimestamp ∧ g < maxTimestamp := by
  have hc : maxBlockGasLimit < maxTimestamp := by decide
  omega

theorem gasLimit_same_valid {p : Nat} (hp : minBlockGasLimit ≤ p) :
    verifyGasLimitStep p p = true := by
  rw [verifyGasLimitStep_iff]
  have hdiv : 0 < p / gasLimitBoundDivisor := by
    have h1 : gasLimitBoundDivisor ≤ minBlockGasLimit := by decide
    have h2 : 0 < gasLimitBoundDivisor := by decide
    rw [Nat.div_pos_iff]
    exact ⟨h2, by omega⟩
  exact ⟨by simp [absDiff, hdiv], minBlockGasLimit_ge_minGasLimit hp⟩

-- Ghost header layout bridging theorems

private theorem ghostLayout_of_london_valid {h : Header}
    (hbf : h.baseFee.isSome = true) (hdis : h.hasDisabledField = false)
    (hfields : checkTreeRootFields true h = .ok) :
    ghostLayout h = .ghost23 := by
  unfold checkTreeRootFields at hfields
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Header.ghostFields,
    List.all_cons, List.all_nil, Bool.and_true] at hfields
  split at hfields
  · rename_i hall
    have hc : h.coinTreeRoot.isSome = true := by
      simp only [Bool.and_eq_true] at hall; exact hall.1
    have hd : h.dataTreeRoot.isSome = true := by
      simp only [Bool.and_eq_true] at hall; exact hall.2.1
    have hm : h.dataMarkerRoot.isSome = true := by
      simp only [Bool.and_eq_true] at hall; exact hall.2.2.1
    have hl1 : h.coinLookupRoot.isSome = true := by
      simp only [Bool.and_eq_true] at hall; exact hall.2.2.2.1
    have hl2 : h.dataLookupRoot.isSome = true := by
      simp only [Bool.and_eq_true] at hall; exact hall.2.2.2.2.1
    have hl3 : h.coinMarkerRoot.isSome = true := by
      simp only [Bool.and_eq_true] at hall; exact hall.2.2.2.2.2.1
    have hl4 : h.lookupDigest.isSome = true := by
      simp only [Bool.and_eq_true] at hall; exact hall.2.2.2.2.2.2
    have hnone : h.baseFee.isNone = false := by
      cases hbf' : h.baseFee <;> simp [hbf'] at hbf ⊢
    unfold ghostLayout Header.lookupFields
    simp [hc, hd, hm, hl1, hl2, hl3, hl4, hnone, hdis]
  · cases hfields

private theorem ghostLayout_of_prelondon_valid {h : Header}
    (hfields : checkTreeRootFields false h = .ok) :
    ghostLayout h = .base := by
  unfold checkTreeRootFields at hfields
  simp only [Bool.not_false, ↓reduceIte, Header.ghostFields,
    List.any_cons, List.any_nil, Bool.or_false] at hfields
  split at hfields
  · cases hfields
  · rename_i hany
    have hc : h.coinTreeRoot.isSome = false := by
      cases h1 : h.coinTreeRoot.isSome <;> simp [h1] at hany ⊢
    have hd : h.dataTreeRoot.isSome = false := by
      cases h1 : h.dataTreeRoot.isSome <;> simp [hc, h1] at hany ⊢
    have hm : h.dataMarkerRoot.isSome = false := by
      cases h1 : h.dataMarkerRoot.isSome <;> simp [hc, hd, h1] at hany ⊢
    have hl1 : h.coinLookupRoot.isSome = false := by
      cases h1 : h.coinLookupRoot.isSome <;> simp [hc, hd, hm, h1] at hany ⊢
    have hl2 : h.dataLookupRoot.isSome = false := by
      cases h1 : h.dataLookupRoot.isSome <;> simp [hc, hd, hm, hl1, h1] at hany ⊢
    have hl3 : h.coinMarkerRoot.isSome = false := by
      cases h1 : h.coinMarkerRoot.isSome <;> simp [hc, hd, hm, hl1, hl2, h1] at hany ⊢
    have hl4 : h.lookupDigest.isSome = false := by
      cases h1 : h.lookupDigest.isSome <;> simp [hc, hd, hm, hl1, hl2, hl3, h1] at hany ⊢
    unfold ghostLayout Header.lookupFields
    simp [hc, hd, hm, hl1, hl2, hl3, hl4]

/-- Bundle of all consensus invariants established by an accepted `verifyHeader` call. -/
def AcceptedInvariants (ctx : VerifyContext) (parent header : Header) (checkSeal : Bool) (sealVal : Nat) : Prop :=
  header.number = parent.number + 1 ∧
  header.parentHash = ctx.parentHash ∧
  header.extraLen ≤ maxExtraDataSize ∧
  parent.time < header.time ∧
  header.time < maxTimestamp ∧
  header.time ≤ ctx.now + ctx.futureDrift ∧
  header.difficulty = ctx.expectedDifficulty ∧
  minBlockGasLimit ≤ header.gasLimit ∧
  header.gasLimit ≤ maxBlockGasLimit ∧
  header.gasUsed ≤ header.gasLimit ∧
  absDiff (effectiveParentGasLimit ctx parent.gasLimit) header.gasLimit <
    effectiveParentGasLimit ctx parent.gasLimit / gasLimitBoundDivisor ∧
  (if ctx.london then header.baseFee = some ctx.expectedBaseFee else header.baseFee = none) ∧
  header.hasDisabledField = false ∧
  (if ctx.london then ghostLayout header = .ghost23 else ghostLayout header = .base) ∧
  header.uncleHash = ctx.emptyUncleHash ∧
  header.mixDigest = 0 ∧
  (checkSeal = true → 0 < header.difficulty ∧ sealVal ≤ maxUint256 / header.difficulty ∧
    sealVal * header.difficulty < 2 ^ 256)

private theorem checkTail_sound {ctx : VerifyContext} {header : Header} {checkSeal : Bool}
    {sealVal : Nat}
    (hok : (if header.uncleHash != ctx.emptyUncleHash then VerifyResult.invalidUncleHash
            else if header.mixDigest != 0 then .invalidMixDigest
            else if !checkSeal then .ok
            else if header.difficulty == 0 then .invalidDifficulty
            else if !sealValid sealVal header.difficulty then .invalidPoW
            else .ok) = .ok) :
    header.uncleHash = ctx.emptyUncleHash ∧
    header.mixDigest = 0 ∧
    (checkSeal = true → 0 < header.difficulty ∧ sealVal ≤ maxUint256 / header.difficulty ∧
      sealVal * header.difficulty < 2 ^ 256) := by
  by_cases hu : header.uncleHash = ctx.emptyUncleHash
  · simp only [hu, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hm : header.mixDigest = 0
    · simp only [hm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
      refine ⟨hu, hm, ?_⟩
      intro hst
      subst hst
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hd0 : header.difficulty = 0
      · simp [hd0] at hok
      · have hdPos : 0 < header.difficulty := Nat.pos_of_ne_zero hd0
        have hdb : (header.difficulty == 0) = false := by simp [hd0]
        simp only [hdb, Bool.false_eq_true, ↓reduceIte] at hok
        cases hsv : sealValid sealVal header.difficulty
        · simp [hsv] at hok
        · have ⟨_, hle⟩ := (sealValid_iff_le_target _ _).mp hsv
          have hmul := (sealValid_iff_mul_lt hdPos).mp hsv
          exact ⟨hdPos, hle, hmul⟩
    · have hmb : (header.mixDigest != 0) = true := by simp [hm]
      simp [hmb] at hok
  · have hub : (header.uncleHash != ctx.emptyUncleHash) = true := by simp [hu]
    simp [hub] at hok

theorem verifyHeader_sound (ctx : VerifyContext) (parent header : Header) (checkSeal : Bool) (sealVal : Nat)
    (hok : verifyHeader ctx parent header checkSeal sealVal = .ok) :
    AcceptedInvariants ctx parent header checkSeal sealVal := by
  unfold verifyHeader at hok
  by_cases hnum : header.number = parent.number + 1
  · simp only [hnum, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hpar : header.parentHash = ctx.parentHash
    · simp only [hpar, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hextra : header.extraLen > maxExtraDataSize
      · simp [hextra] at hok
      · simp only [hextra, ↓reduceIte] at hok
        have hextraLe : header.extraLen ≤ maxExtraDataSize := by omega
        cases hts : checkTimestamp ctx.futureDrift parent.time header.time ctx.now with
        | overflow => simp [hts] at hok
        | notAfterParent => simp [hts] at hok
        | future => simp [hts] at hok
        | ok =>
          simp only [hts] at hok
          have ⟨ht1, ht2, ht3⟩ := (checkTimestamp_ok_iff _ _ _ _).mp hts
          by_cases hdiff : header.difficulty = ctx.expectedDifficulty
          · simp only [hdiff, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
            by_cases hgasMax : header.gasLimit > maxBlockGasLimit
            · simp [hgasMax] at hok
            · simp only [hgasMax, ↓reduceIte] at hok
              by_cases hgasMin : header.gasLimit < minBlockGasLimit
              · simp [hgasMin] at hok
              · simp only [hgasMin, ↓reduceIte] at hok
                by_cases hgasUsed : header.gasUsed > header.gasLimit
                · simp [hgasUsed] at hok
                · simp only [hgasUsed, ↓reduceIte] at hok
                  have hgasMaxLe : header.gasLimit ≤ maxBlockGasLimit := by omega
                  have hgasMinGe : minBlockGasLimit ≤ header.gasLimit := by omega
                  have hgasUsedLe : header.gasUsed ≤ header.gasLimit := by omega
                  cases hlondon : ctx.london with
                  | false =>
                    simp only [hlondon, Bool.not_false, ↓reduceIte] at hok
                    cases hbf : header.baseFee with
                    | some v => simp [hbf] at hok
                    | none =>
                      simp only [hbf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hok
                      cases hstep : verifyGasLimitStep parent.gasLimit header.gasLimit with
                      | false => simp [hstep] at hok
                      | true =>
                        simp only [hstep, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                        have ⟨hstepLt, _⟩ := (verifyGasLimitStep_iff _ _).mp hstep
                        cases hdis : header.hasDisabledField with
                        | true => simp [hdis] at hok
                        | false =>
                          simp only [hdis, Bool.false_eq_true, ↓reduceIte] at hok
                          cases htree : checkTreeRootFields false header with
                          | unsupported => simp [htree] at hok
                          | missing => simp [htree] at hok
                          | ok =>
                            simp only [htree] at hok
                            have hlay := ghostLayout_of_prelondon_valid htree
                            rw [← hdiff] at hok
                            have ⟨huncleEq, hmixEq, hseal⟩ := checkTail_sound hok
                            have heff : effectiveParentGasLimit ctx parent.gasLimit = parent.gasLimit := by
                              simp [effectiveParentGasLimit, hlondon]
                            exact ⟨hnum, hpar, hextraLe, ht1, ht2, ht3, hdiff, hgasMinGe, hgasMaxLe,
                              hgasUsedLe, by rw [heff]; exact hstepLt, by simp [hlondon, hbf], hdis,
                              by simp [hlondon, hlay], huncleEq, hmixEq, hseal⟩
                  | true =>
                    simp only [hlondon, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                    cases hstep : verifyGasLimitStep (effectiveParentGasLimit ctx parent.gasLimit) header.gasLimit with
                    | false => simp [hstep] at hok
                    | true =>
                      simp only [hstep, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                      have ⟨hstepLt, _⟩ := (verifyGasLimitStep_iff _ _).mp hstep
                      by_cases hbf : header.baseFee = some ctx.expectedBaseFee
                      · simp only [hbf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
                        cases hdis : header.hasDisabledField with
                        | true => simp [hdis] at hok
                        | false =>
                          simp only [hdis, Bool.false_eq_true, ↓reduceIte] at hok
                          cases htree : checkTreeRootFields true header with
                          | unsupported => simp [htree] at hok
                          | missing => simp [htree] at hok
                          | ok =>
                            simp only [htree] at hok
                            have hlay := ghostLayout_of_london_valid (by simp [hbf]) hdis htree
                            rw [← hdiff] at hok
                            have ⟨huncleEq, hmixEq, hseal⟩ := checkTail_sound hok
                            exact ⟨hnum, hpar, hextraLe, ht1, ht2, ht3, hdiff, hgasMinGe, hgasMaxLe,
                              hgasUsedLe, hstepLt, by simp [hlondon, hbf], hdis,
                              by simp [hlondon, hlay], huncleEq, hmixEq, hseal⟩
                      · have hbfb : (header.baseFee != some ctx.expectedBaseFee) = true := by simp [hbf]
                        simp [hbfb] at hok
          · have hdb : (header.difficulty != ctx.expectedDifficulty) = true := by simp [hdiff]
            simp [hdb] at hok
    · have hpb : (header.parentHash != ctx.parentHash) = true := by simp [hpar]
      simp [hpb] at hok
  · have hnb : (header.number != parent.number + 1) = true := by simp [hnum]
    simp [hnb] at hok

theorem accepted_london_ghostLayout23 {ctx : VerifyContext} {parent header : Header}
    {checkSeal : Bool} {sealVal : Nat} (hl : ctx.london = true)
    (hok : verifyHeader ctx parent header checkSeal sealVal = .ok) :
    ghostLayout header = .ghost23 := by
  have hinv := verifyHeader_sound ctx parent header checkSeal sealVal hok
  simpa [hl] using hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1

-- Unconditional rejection theorems

theorem reject_zero_difficulty_sealed (ctx : VerifyContext) (parent header : Header) (sealVal : Nat)
    (hd : header.difficulty = 0) :
    verifyHeader ctx parent header true sealVal ≠ .ok := by
  intro hok
  have hinv := verifyHeader_sound ctx parent header true sealVal hok
  have ⟨hpos, _, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl
  omega

theorem reject_zero_diff_positive_target (ctx : VerifyContext) (parent header : Header)
    (checkSeal : Bool) (sealVal : Nat) (hexp : 0 < ctx.expectedDifficulty) (hd : header.difficulty = 0) :
    verifyHeader ctx parent header checkSeal sealVal ≠ .ok := by
  intro hok
  have hinv := verifyHeader_sound ctx parent header checkSeal sealVal hok
  have heq := hinv.2.2.2.2.2.2.1
  omega

theorem reject_seal_above_target (ctx : VerifyContext) (parent header : Header) (sealVal : Nat)
    (hgt : maxUint256 / header.difficulty < sealVal) :
    verifyHeader ctx parent header true sealVal ≠ .ok := by
  intro hok
  have hinv := verifyHeader_sound ctx parent header true sealVal hok
  have ⟨_, hle, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl
  omega

theorem reject_wrong_number (ctx : VerifyContext) (parent header : Header) (checkSeal : Bool) (sealVal : Nat)
    (hne : header.number ≠ parent.number + 1) :
    verifyHeader ctx parent header checkSeal sealVal = .invalidNumber := by
  unfold verifyHeader
  simp [hne]

theorem reject_non_increasing_time (ctx : VerifyContext) (parent header : Header)
    (checkSeal : Bool) (sealVal : Nat) (hle : header.time ≤ parent.time) :
    verifyHeader ctx parent header checkSeal sealVal ≠ .ok := by
  intro hok
  have hinv := verifyHeader_sound ctx parent header checkSeal sealVal hok
  have hlt := hinv.2.2.2.1
  omega

theorem reject_future_drift (ctx : VerifyContext) (parent header : Header)
    (checkSeal : Bool) (sealVal : Nat) (hgt : ctx.now + ctx.futureDrift < header.time) :
    verifyHeader ctx parent header checkSeal sealVal ≠ .ok := by
  intro hok
  have hinv := verifyHeader_sound ctx parent header checkSeal sealVal hok
  have hle := hinv.2.2.2.2.2.1
  omega

theorem reject_gas_limit_out_of_range (ctx : VerifyContext) (parent header : Header)
    (checkSeal : Bool) (sealVal : Nat)
    (hbad : header.gasLimit < minBlockGasLimit ∨ maxBlockGasLimit < header.gasLimit) :
    verifyHeader ctx parent header checkSeal sealVal ≠ .ok := by
  intro hok
  have hinv := verifyHeader_sound ctx parent header checkSeal sealVal hok
  have hmin := hinv.2.2.2.2.2.2.2.1
  have hmax := hinv.2.2.2.2.2.2.2.2.1
  omega

theorem reject_gas_step_too_large (ctx : VerifyContext) (parent header : Header)
    (checkSeal : Bool) (sealVal : Nat)
    (hbad : effectiveParentGasLimit ctx parent.gasLimit / gasLimitBoundDivisor ≤
      absDiff (effectiveParentGasLimit ctx parent.gasLimit) header.gasLimit) :
    verifyHeader ctx parent header checkSeal sealVal ≠ .ok := by
  intro hok
  have hinv := verifyHeader_sound ctx parent header checkSeal sealVal hok
  have hlt := hinv.2.2.2.2.2.2.2.2.2.2.1
  omega

theorem reject_non_empty_uncle_hash (ctx : VerifyContext) (parent header : Header)
    (checkSeal : Bool) (sealVal : Nat) (hne : header.uncleHash ≠ ctx.emptyUncleHash) :
    verifyHeader ctx parent header checkSeal sealVal ≠ .ok := by
  intro hok
  have hinv := verifyHeader_sound ctx parent header checkSeal sealVal hok
  exact hne hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem reject_non_zero_mix_digest (ctx : VerifyContext) (parent header : Header)
    (checkSeal : Bool) (sealVal : Nat) (hne : header.mixDigest ≠ 0) :
    verifyHeader ctx parent header checkSeal sealVal ≠ .ok := by
  intro hok
  have hinv := verifyHeader_sound ctx parent header checkSeal sealVal hok
  exact hne hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem reject_uncles_present {n : Nat} (hn : 0 < n) :
    verifyUncles n = false := by
  unfold verifyUncles
  simp [Nat.ne_of_gt hn]

theorem reject_non_ghost23_under_london (ctx : VerifyContext) (parent header : Header)
    (checkSeal : Bool) (sealVal : Nat) (hl : ctx.london = true) (hbad : ghostLayout header ≠ .ghost23) :
    verifyHeader ctx parent header checkSeal sealVal ≠ .ok := by
  intro hok
  exact hbad (accepted_london_ghostLayout23 hl hok)

private theorem checkTree_of_ghost23 {h : Header} (hlay : ghostLayout h = .ghost23) :
    checkTreeRootFields true h = .ok := by
  unfold ghostLayout Header.lookupFields at hlay
  cases h1 : h.coinTreeRoot.isSome <;> cases h2 : h.dataTreeRoot.isSome <;>
  cases h3 : h.dataMarkerRoot.isSome
  all_goals simp only [h1, h2, h3, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
    Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hlay
  · split at hlay <;> cases hlay
  · cases hlay
  · cases hlay
  · cases hlay
  · cases hlay
  · cases hlay
  · cases hlay
  · cases h4 : h.coinLookupRoot.isSome <;> cases h5 : h.dataLookupRoot.isSome <;>
    cases h6 : h.coinMarkerRoot.isSome <;> cases h7 : h.lookupDigest.isSome
    all_goals simp only [h4, h5, h6, h7, List.filter_cons, List.filter_nil, List.length_cons,
      List.length_nil, ↓reduceIte, Bool.false_eq_true] at hlay
    all_goals try (
      cases hb : h.baseFee.isNone <;> cases hd : h.hasDisabledField <;>
      simp [hb, hd] at hlay)
    unfold checkTreeRootFields Header.ghostFields
    simp [h1, h2, h3, h4, h5, h6, h7]

private theorem checkTree_of_base {h : Header} (hlay : ghostLayout h = .base) :
    checkTreeRootFields false h = .ok := by
  unfold ghostLayout Header.lookupFields at hlay
  cases h1 : h.coinTreeRoot.isSome <;> cases h2 : h.dataTreeRoot.isSome <;>
  cases h3 : h.dataMarkerRoot.isSome
  all_goals simp only [h1, h2, h3, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
    Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hlay
  · cases h4 : h.coinLookupRoot.isSome <;> cases h5 : h.dataLookupRoot.isSome <;>
    cases h6 : h.coinMarkerRoot.isSome <;> cases h7 : h.lookupDigest.isSome
    all_goals simp only [h4, h5, h6, h7, List.filter_cons, List.filter_nil, List.length_cons,
      List.length_nil, ↓reduceIte, Bool.false_eq_true] at hlay
    all_goals try cases hlay
    unfold checkTreeRootFields Header.ghostFields
    simp [h1, h2, h3, h4, h5, h6, h7]
  · cases hlay
  · cases hlay
  · cases hlay
  · cases hlay
  · cases hlay
  · cases hlay
  · split at hlay
    · cases hlay
    · split at hlay
      · cases hlay
      · split at hlay
        · cases hlay
        · split at hlay <;> cases hlay

theorem verifyHeader_complete (ctx : VerifyContext) (parent header : Header)
    (checkSeal : Bool) (sealVal : Nat)
    (hinv : AcceptedInvariants ctx parent header checkSeal sealVal) :
    verifyHeader ctx parent header checkSeal sealVal = .ok := by
  rcases hinv with ⟨hnum, hpar, hextra, ht1, ht2, ht3, hdiff, hgasMin, hgasMax, hgasUsed,
    hstepLt, hbf, hdis, hlay, huncle, hmix, hseal⟩
  have hts : checkTimestamp ctx.futureDrift parent.time header.time ctx.now = .ok :=
    (checkTimestamp_ok_iff _ _ _ _).mpr ⟨ht1, ht2, ht3⟩
  have hgasMinBase := minBlockGasLimit_ge_minGasLimit hgasMin
  have hstepTrue : verifyGasLimitStep (effectiveParentGasLimit ctx parent.gasLimit) header.gasLimit = true :=
    (verifyGasLimitStep_iff _ _).mpr ⟨hstepLt, hgasMinBase⟩
  have hnotExtra : ¬(header.extraLen > maxExtraDataSize) := by omega
  have hnotMax : ¬(header.gasLimit > maxBlockGasLimit) := by omega
  have hnotMin : ¬(header.gasLimit < minBlockGasLimit) := by omega
  have hnotUsed : ¬(header.gasUsed > header.gasLimit) := by omega
  unfold verifyHeader
  simp only [hnum, hpar, hnotExtra, hts, hdiff, hnotMax, hnotMin, hnotUsed,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  cases hlondon : ctx.london with
  | false =>
    simp only [hlondon, Bool.false_eq_true, ↓reduceIte] at hbf hlay
    simp only [Bool.not_false, ↓reduceIte]
    have heff : effectiveParentGasLimit ctx parent.gasLimit = parent.gasLimit := by
      simp [effectiveParentGasLimit, hlondon]
    rw [heff] at hstepTrue
    have htree := checkTree_of_base hlay
    simp only [hbf, Option.isSome_none, hstepTrue, Bool.not_true, hdis, htree, huncle, hmix,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases checkSeal with
    | false => rfl
    | true =>
      have ⟨hdPos, hle, _⟩ := hseal rfl
      have hdNe : (ctx.expectedDifficulty == 0) = false := by
        rw [← hdiff]; simp [Nat.ne_of_gt hdPos]
      have hsv : sealValid sealVal ctx.expectedDifficulty = true := by
        rw [← hdiff]
        exact (sealValid_iff_le_target _ _).mpr ⟨hdPos, hle⟩
      simp [hdNe, hsv]
  | true =>
    simp only [hlondon, ↓reduceIte] at hbf hlay
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have htree := checkTree_of_ghost23 hlay
    simp only [hstepTrue, Bool.not_true, hbf, hdis, htree, huncle, hmix,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases checkSeal with
    | false => rfl
    | true =>
      have ⟨hdPos, hle, _⟩ := hseal rfl
      have hdNe : (ctx.expectedDifficulty == 0) = false := by
        rw [← hdiff]; simp [Nat.ne_of_gt hdPos]
      have hsv : sealValid sealVal ctx.expectedDifficulty = true := by
        rw [← hdiff]
        exact (sealValid_iff_le_target _ _).mpr ⟨hdPos, hle⟩
      simp [hdNe, hsv]

theorem verifyHeader_iff (ctx : VerifyContext) (parent header : Header)
    (checkSeal : Bool) (sealVal : Nat) :
    verifyHeader ctx parent header checkSeal sealVal = .ok ↔
      AcceptedInvariants ctx parent header checkSeal sealVal :=
  ⟨verifyHeader_sound ctx parent header checkSeal sealVal,
   verifyHeader_complete ctx parent header checkSeal sealVal⟩

theorem sealer_matches_verifier {drift time now diff sealVal : Nat}
    (hd : 0 < diff) (hdelay : sealDelaySeconds drift time now = 0)
    (hle : sealVal ≤ maxUint256 / diff) :
    time ≤ now + drift ∧ sealValid sealVal diff = true ∧ sealVal * diff < 2 ^ 256 := by
  have ht := (sealDelay_zero_iff drift time now).mp hdelay
  have hs := (sealValid_iff_le_target sealVal diff).mpr ⟨hd, hle⟩
  have hm := (sealValid_iff_mul_lt hd).mp hs
  exact ⟨ht, hs, hm⟩

end Ghost.RandomX

#print axioms Ghost.RandomX.sealValid_zero_difficulty
#print axioms Ghost.RandomX.sealValid_iff_le_target
#print axioms Ghost.RandomX.sealValid_iff_mul_lt
#print axioms Ghost.RandomX.sealValid_reject_above_target
#print axioms Ghost.RandomX.sealValid_mono_difficulty
#print axioms Ghost.RandomX.sealValid_diff_one
#print axioms Ghost.RandomX.sealInput_injective
#print axioms Ghost.RandomX.checkTimestamp_ok_iff
#print axioms Ghost.RandomX.sealDelay_zero_iff
#print axioms Ghost.RandomX.sealDelay_matches_future_drift
#print axioms Ghost.RandomX.minBlockGasLimit_ge_minGasLimit
#print axioms Ghost.RandomX.verifyGasLimitStep_iff
#print axioms Ghost.RandomX.gasLimit_signed_safe
#print axioms Ghost.RandomX.gasLimit_same_valid
#print axioms Ghost.RandomX.verifyHeader_sound
#print axioms Ghost.RandomX.verifyHeader_complete
#print axioms Ghost.RandomX.verifyHeader_iff
#print axioms Ghost.RandomX.accepted_london_ghostLayout23
#print axioms Ghost.RandomX.reject_zero_difficulty_sealed
#print axioms Ghost.RandomX.reject_zero_diff_positive_target
#print axioms Ghost.RandomX.reject_seal_above_target
#print axioms Ghost.RandomX.reject_wrong_number
#print axioms Ghost.RandomX.reject_non_increasing_time
#print axioms Ghost.RandomX.reject_future_drift
#print axioms Ghost.RandomX.reject_gas_limit_out_of_range
#print axioms Ghost.RandomX.reject_gas_step_too_large
#print axioms Ghost.RandomX.reject_non_empty_uncle_hash
#print axioms Ghost.RandomX.reject_non_zero_mix_digest
#print axioms Ghost.RandomX.reject_uncles_present
#print axioms Ghost.RandomX.reject_non_ghost23_under_london
#print axioms Ghost.RandomX.sealer_matches_verifier
