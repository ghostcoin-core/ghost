import PoolLayout

namespace Ghost.TxPool

/-- Consensus type-byte verdict (`types.CheckTxType`). -/
inductive TypeVerdict where
  | accepted
  | secp256k1Refused
  | unsupported
deriving DecidableEq, Repr

/-- Subpool target selected by `TxPool.Add` over `[legacyPool, ghostPool]`. -/
inductive SubpoolRoute where
  | legacyPool
  | ghostPool
  | refusedUnsupported
deriving DecidableEq, Repr

/-- Dispatch target inside `ghostpool.Pool.add`. -/
inductive GhostDispatch where
  | reveal
  | action
  | bundle
  | publicRoot
  | unsupported
deriving DecidableEq, Repr

/-- First-stage type gate of `txpool.ValidateTransaction` (before size, state, or proof). -/
inductive ValidateTypeGate where
  | ok
  | secp256k1Refused
  | unsupported
deriving DecidableEq, Repr

def isSecp256k1Type (t : Nat) : Bool :=
  t == legacyTxType || t == accessListTxType || t == dynamicFeeTxType ||
    t == blobTxType || t == setCodeTxType

def checkTxType (t : Nat) : TypeVerdict :=
  if t == ghostRevealTxType || t == ghostDataRevealTxType || t == ghostAccountTxType ||
      t == ghostPolicyRevealTxType || t == ghostPolicyActionTxType || t == ghostBundleTxType ||
      t == ghostPublicRootTxType || t == ghostBindingTxType then
    .accepted
  else if isSecp256k1Type t then
    .secp256k1Refused
  else
    .unsupported

/-- `Transaction.IsGhostReveal` in `core/types/tx_ghost_private.go`. -/
def isGhostReveal (t : Nat) : Bool :=
  t == ghostRevealTxType || t == ghostDataRevealTxType ||
    t == ghostPolicyRevealTxType || t == ghostPolicyActionTxType

/-- `LegacyPool.Filter` in `core/txpool/legacypool/legacypool.go`. -/
def legacyFilter (ghostAccounts : Bool) (t : Nat) : Bool :=
  (t == ghostAccountTxType) && ghostAccounts

/-- `ghostpool.Pool.Filter` in `core/txpool/ghostpool/ghostpool.go`. -/
def ghostFilter (t : Nat) : Bool :=
  t == ghostBundleTxType || t == ghostPublicRootTxType || isGhostReveal t

/-- `BlobPool.Filter` in `core/txpool/blobpool/blobpool.go`. -/
def blobFilter (_t : Nat) : Bool := false

/-- `emptyTxOfType` in `core/txpool/txpool.go` (non-nil iff `true`). -/
def emptyTxOfType (t : Nat) : Bool :=
  t == legacyTxType || t == accessListTxType || t == dynamicFeeTxType ||
    t == ghostRevealTxType || t == ghostDataRevealTxType || t == ghostAccountTxType ||
    t == ghostPolicyRevealTxType || t == ghostPolicyActionTxType || t == ghostBundleTxType

/-- `TxPool.Add` routing across `[legacyPool, ghostPool]`. -/
def routeSubpool (ghostAccounts : Bool) (t : Nat) : SubpoolRoute :=
  if legacyFilter ghostAccounts t then .legacyPool
  else if ghostFilter t then .ghostPool
  else .refusedUnsupported

/-- `TxPool.FilterType` in `core/txpool/txpool.go`. -/
def filterType (ghostAccounts : Bool) (t : Nat) : Bool :=
  emptyTxOfType t && (legacyFilter ghostAccounts t || ghostFilter t)

/-- Type gate at the top of `txpool.ValidateTransaction`. -/
def validateTypeGate (acceptGhostAccount : Bool) (t : Nat) : ValidateTypeGate :=
  match checkTxType t with
  | .secp256k1Refused => .secp256k1Refused
  | .unsupported => .unsupported
  | .accepted =>
    if t == ghostAccountTxType && acceptGhostAccount then .ok
    else .unsupported

/-- Internal dispatch inside `ghostpool.Pool.add`. -/
def ghostDispatch (t : Nat) : GhostDispatch :=
  if !ghostFilter t then .unsupported
  else if t == ghostPolicyActionTxType then .action
  else if t == ghostBundleTxType then .bundle
  else if t == ghostPublicRootTxType then .publicRoot
  else .reveal

theorem disjointFilters (ga : Bool) (t : Nat) :
    ¬ (legacyFilter ga t = true ∧ ghostFilter t = true) := by
  cases ga <;> simp [legacyFilter, ghostFilter, isGhostReveal, ghostAccountTxType,
    ghostBundleTxType, ghostPublicRootTxType, ghostRevealTxType, ghostDataRevealTxType,
    ghostPolicyRevealTxType, ghostPolicyActionTxType] <;> omega

theorem routeOrderIndependent (ga : Bool) (t : Nat) :
    (if ghostFilter t then SubpoolRoute.ghostPool
     else if legacyFilter ga t then SubpoolRoute.legacyPool
     else SubpoolRoute.refusedUnsupported) = routeSubpool ga t := by
  have h := disjointFilters ga t
  unfold routeSubpool
  cases hg : ghostFilter t <;> cases hl : legacyFilter ga t <;> simp_all

theorem routeDeterministic (ga : Bool) (t : Nat) :
    (routeSubpool ga t = .legacyPool ↔ (ga = true ∧ t = ghostAccountTxType)) ∧
    (routeSubpool ga t = .ghostPool ↔
      (t = ghostRevealTxType ∨ t = ghostDataRevealTxType ∨ t = ghostPolicyRevealTxType ∨
       t = ghostPolicyActionTxType ∨ t = ghostBundleTxType ∨ t = ghostPublicRootTxType)) := by
  constructor
  · cases ga
    · simp only [routeSubpool, legacyFilter, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        false_and, iff_false]
      split <;> simp
    · simp only [routeSubpool, legacyFilter, Bool.and_true, beq_iff_eq, true_and]
      by_cases h82 : t = ghostAccountTxType
      · simp [h82]
      · simp only [h82, ↓reduceIte, iff_false]
        split <;> simp
  · cases ga <;> simp [routeSubpool, legacyFilter, ghostFilter, isGhostReveal,
      ghostAccountTxType, ghostBundleTxType, ghostPublicRootTxType, ghostRevealTxType,
      ghostDataRevealTxType, ghostPolicyRevealTxType, ghostPolicyActionTxType]
    · constructor <;> intro h <;> omega
    · by_cases h82 : t = 82
      · subst h82; decide
      · simp [h82]; constructor <;> intro h <;> omega

theorem bindingRefusedByAllSubpools (ga : Bool) :
    legacyFilter ga ghostBindingTxType = false ∧
    ghostFilter ghostBindingTxType = false ∧
    blobFilter ghostBindingTxType = false ∧
    routeSubpool ga ghostBindingTxType = .refusedUnsupported ∧
    filterType ga ghostBindingTxType = false := by
  cases ga <;> decide

theorem bindingRefusedBeforeState (accept : Bool) :
    validateTypeGate accept ghostBindingTxType = .unsupported ∧
    ghostDispatch ghostBindingTxType = .unsupported := by
  cases accept <;> decide

theorem legacySecpRefused (t : Nat) (h : isSecp256k1Type t = true) (ga accept : Bool) :
    checkTxType t = .secp256k1Refused ∧
    routeSubpool ga t = .refusedUnsupported ∧
    filterType ga t = false ∧
    validateTypeGate accept t = .secp256k1Refused := by
  simp only [isSecp256k1Type, Bool.or_eq_true, beq_iff_eq, legacyTxType, accessListTxType,
    dynamicFeeTxType, blobTxType, setCodeTxType] at h
  rcases h with (((rfl | rfl) | rfl) | rfl) | rfl <;> cases ga <;> cases accept <;> decide

theorem directRevealRefused (ga accept : Bool) :
    checkTxType ghostDirectRevealTxType = .unsupported ∧
    routeSubpool ga ghostDirectRevealTxType = .refusedUnsupported ∧
    filterType ga ghostDirectRevealTxType = false ∧
    validateTypeGate accept ghostDirectRevealTxType = .unsupported ∧
    ghostDispatch ghostDirectRevealTxType = .unsupported := by
  cases ga <;> cases accept <;> decide

theorem publicRootNotFetched (ga : Bool) :
    filterType ga ghostPublicRootTxType = false ∧
    ghostFilter ghostPublicRootTxType = true ∧
    legacyFilter ga ghostPublicRootTxType = false ∧
    ghostDispatch ghostPublicRootTxType = .publicRoot := by
  cases ga <;> decide

theorem validateOnlyAccount (accept : Bool) (t : Nat) :
    validateTypeGate accept t = .ok ↔ (accept = true ∧ t = ghostAccountTxType) := by
  cases accept <;> simp [validateTypeGate, checkTxType, isSecp256k1Type,
    legacyTxType, accessListTxType, dynamicFeeTxType, blobTxType, setCodeTxType,
    ghostRevealTxType, ghostDataRevealTxType, ghostAccountTxType, ghostPolicyRevealTxType,
    ghostPolicyActionTxType, ghostBundleTxType, ghostPublicRootTxType, ghostBindingTxType]
  · split <;> simp
  · by_cases h : t = 82
    · subst h; simp
    · split <;> simp [h]

theorem routedImpliesConsensusAccepted (ga : Bool) (t : Nat)
    (h : routeSubpool ga t ≠ .refusedUnsupported) :
    checkTxType t = .accepted := by
  have ⟨hl, hg⟩ := routeDeterministic ga t
  cases hr : routeSubpool ga t with
  | refusedUnsupported => exact absurd hr h
  | legacyPool =>
    have ⟨_, ht⟩ := hl.mp hr
    subst ht; decide
  | ghostPool =>
    have ht := hg.mp hr
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem ghostDispatchComplete (t : Nat) :
    ghostFilter t = true ↔ ghostDispatch t ≠ .unsupported := by
  unfold ghostDispatch
  cases hg : ghostFilter t
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_iff]
    split
    · simp
    · split
      · simp
      · split <;> simp

theorem blobPoolAlwaysRefuses (t : Nat) : blobFilter t = false := rfl

end Ghost.TxPool

#print axioms Ghost.TxPool.disjointFilters
#print axioms Ghost.TxPool.routeOrderIndependent
#print axioms Ghost.TxPool.routeDeterministic
#print axioms Ghost.TxPool.bindingRefusedByAllSubpools
#print axioms Ghost.TxPool.bindingRefusedBeforeState
#print axioms Ghost.TxPool.legacySecpRefused
#print axioms Ghost.TxPool.directRevealRefused
#print axioms Ghost.TxPool.publicRootNotFetched
#print axioms Ghost.TxPool.validateOnlyAccount
#print axioms Ghost.TxPool.routedImpliesConsensusAccepted
#print axioms Ghost.TxPool.ghostDispatchComplete
#print axioms Ghost.TxPool.blobPoolAlwaysRefuses
