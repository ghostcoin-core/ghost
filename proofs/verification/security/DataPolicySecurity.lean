import Primitives

namespace Ghost.Security.DataPolicy

open Ghost.Security

/-! ### S6: Data Reveal / Revoke Content-Fingerprint Binding & Holding Unspentness -/

/-- Exact concrete bound for S6 content-fingerprint binding on reveal/revoke:
    `starkExtract + 33 * keccakColl + keccakPre`. -/
def s6ContentBound (A : CryptoAssumptions) : Adv :=
  A.starkExtract + Adv.scale 33 A.keccakColl + A.keccakPre

/-- S6 data reveal/revoke content-fingerprint experiment: substituting plaintext
    for a fixed honest commitment under an authentic 32-level data tree requires
    extraction failure, a 32-level path / empty-leaf collision, or a content-
    fingerprint second preimage on `ghost/content-fingerprint/v1`. -/
structure S6ContentExp (A : CryptoAssumptions) where
  cfSubstituteProb : Adv
  extractFailProb : Adv
  dataPathAttack : MerklePathAttack A Pins.dataTreeDepth
  cfSecondPreProb : Adv
  decompose : cfSubstituteProb ≤ extractFailProb + dataPathAttack.nonOccupiedProb + cfSecondPreProb
  extractBound : extractFailProb ≤ A.starkExtract
  cfPreBound : cfSecondPreProb ≤ A.keccakPre

/-- S6 (Data Reveal / Revoke Content-Fingerprint Binding):
    `cfSubstituteProb ≤ starkExtract + 33 * keccakColl + keccakPre`. -/
theorem s6_content_fingerprint_binding (A : CryptoAssumptions) (exp : S6ContentExp A) :
    exp.cfSubstituteProb ≤ s6ContentBound A := by
  have hpath := merklePathBinding A Pins.dataTreeDepth exp.dataPathAttack
  have h1 := Adv.add_le_add exp.extractBound hpath
  exact Adv.le_trans exp.decompose (Adv.add_le_add h1 exp.cfPreBound)

/-- Ordered marker-set gap invariant: `low` is in the set and `next` is its
    immediate successor (or `next = 0` at the tail), so no element of `spentSet`
    lies strictly between `low` and `next` (or strictly above `low` when
    `next = 0`). -/
def OrderedGap (spentSet : List Nat) (low next : Nat) : Prop :=
  ∀ m ∈ spentSet, m ≤ low ∨ (next ≠ 0 ∧ next ≤ m)

/-- Deterministic non-membership theorem for the ordered marker-set gap check:
    if `(low, next)` is an authentic ordered gap and `low < marker` with
    (`next = 0 ∨ marker < next`), then `marker` is NOT in `spentSet`. -/
theorem ordered_gap_excludes_member (spentSet : List Nat) (low next marker : Nat)
    (hgap : OrderedGap spentSet low next)
    (hlo : low < marker)
    (hhi : next = 0 ∨ marker < next) :
    marker ∉ spentSet := by
  intro hmem
  rcases hgap marker hmem with hle | ⟨hne, hge⟩
  · omega
  · rcases hhi with hzero | hlt
    · exact hne hzero
    · omega

/-- Exact concrete bound for S6 holding unspentness against an authentic
    40-level ordered marker-set snapshot: `starkExtract + 41 * keccakColl`. -/
def s6HoldingBound (A : CryptoAssumptions) : Adv :=
  A.starkExtract + Adv.scale 41 A.keccakColl

/-- S6 holding unspentness experiment against an authentic 40-level ordered
    marker-set snapshot (`MARKER_SET_DEPTH = 40`). -/
structure S6HoldingExp (A : CryptoAssumptions) where
  spentHoldingProb : Adv
  extractFailProb : Adv
  markerSetAttack : MerklePathAttack A Pins.markerSetDepth
  decompose : spentHoldingProb ≤ extractFailProb + markerSetAttack.nonOccupiedProb
  extractBound : extractFailProb ≤ A.starkExtract

/-- S6 (Holding Unspentness): proving holding for an already-spent marker
    against an authentic 40-level ordered marker-set snapshot occurs with
    probability `≤ starkExtract + 41 * keccakColl`. -/
theorem s6_holding_unspentness (A : CryptoAssumptions) (exp : S6HoldingExp A) :
    exp.spentHoldingProb ≤ s6HoldingBound A := by
  have hpath := merklePathBinding_40 A exp.markerSetAttack
  exact Adv.le_trans exp.decompose (Adv.add_le_add exp.extractBound hpath)

/-- Tightness check: S6 holding cannot drop the 41st (leaf/empty) collision term
    when assumptions are positive. -/
theorem s6_holding_requires_41_collisions (A : CryptoAssumptions) (hpos : AllPositive A) :
    ¬ (s6HoldingBound A ≤ A.starkExtract + Adv.scale 40 A.keccakColl) := by
  apply Adv.not_le_of_lt
  have h1 : A.starkExtract + Adv.scale 40 A.keccakColl <
      (A.starkExtract + Adv.scale 40 A.keccakColl) + A.keccakColl :=
    Adv.lt_add_of_pos_right _ _ hpos.keccakCollPos
  have h2 : (A.starkExtract + Adv.scale 40 A.keccakColl) + A.keccakColl ≤ s6HoldingBound A := by
    refine Adv.le_trans (Adv.le_of_eqv (Adv.add_assoc_eqv _ _ _)) ?_
    exact Adv.add_le_add_left A.starkExtract
      (Adv.le_of_eqv (Adv.eqv_symm (Adv.scale_succ_eqv 40 A.keccakColl)))
  exact Adv.lt_of_lt_of_le h1 h2

/-! ### S6r: Holding Proof Reuse Under Altered Context -/

/-- Verifier context bound into `ghost/hold-binding/v1`. -/
structure HoldContext where
  verifierId : Nat
  chainDomain : Nat
  challenge : Nat
deriving DecidableEq, Repr

def holdBindingInput (ctx : HoldContext) (extraFields : List Nat) : TaggedInput :=
  ⟨Pins.tagHoldBinding, ctx.verifierId :: ctx.chainDomain :: ctx.challenge :: extraFields⟩

/-- Constructive S6r context binding: altering the verifier ID, chain domain,
    or challenge produces distinct `ghost/hold-binding/v1` inputs, so equal
    binding digests yield an explicit Keccak-256 collision. -/
def s6r_context_change_collision (H : TaggedInput → Nat)
    (ctx1 ctx2 : HoldContext) (extra1 extra2 : List Nat)
    (hdiff : ctx1 ≠ ctx2)
    (hsame : H (holdBindingInput ctx1 extra1) = H (holdBindingInput ctx2 extra2)) :
    HashCollision H :=
  tagged_distinct_payload_collision H
    (holdBindingInput ctx1 extra1) (holdBindingInput ctx2 extra2)
    (by
      intro hpay
      simp only [holdBindingInput, List.cons.injEq] at hpay
      obtain ⟨hv, hc, hch, _⟩ := hpay
      apply hdiff
      cases ctx1; cases ctx2
      simp only at hv hc hch
      subst hv; subst hc; subst hch
      rfl)
    hsame

/-- S6r concrete bound: transcript soundness + binding collision. -/
def s6rBound (A : CryptoAssumptions) : Adv :=
  A.starkExtract + A.keccakColl

/-- S6r adaptive concrete bound under recorded honest holding queries. -/
def s6rAdaptiveBound (A : CryptoAssumptions) : Adv :=
  A.starkSimExt + A.keccakColl

structure S6rExperiment (A : CryptoAssumptions) where
  reuseProb : Adv
  transcriptSoundFailProb : Adv
  bindingCollProb : Adv
  decompose : reuseProb ≤ transcriptSoundFailProb + bindingCollProb
  transcriptBound : transcriptSoundFailProb ≤ A.starkExtract
  bindingCollBound : bindingCollProb ≤ A.keccakColl

structure S6rAdaptiveExperiment (A : CryptoAssumptions) where
  reuseProb : Adv
  simExtFailProb : Adv
  bindingCollProb : Adv
  decompose : reuseProb ≤ simExtFailProb + bindingCollProb
  simExtBound : simExtFailProb ≤ A.starkSimExt
  bindingCollBound : bindingCollProb ≤ A.keccakColl

/-- S6r (Holding Proof Reuse): reusing a holding proof under an altered
    verifier ID, chain domain, or challenge reduces to transcript soundness
    plus binding collision (`≤ starkExtract + keccakColl`). -/
theorem s6r_holding_proof_reuse (A : CryptoAssumptions) (exp : S6rExperiment A) :
    exp.reuseProb ≤ s6rBound A :=
  Adv.le_trans exp.decompose (Adv.add_le_add exp.transcriptBound exp.bindingCollBound)

/-- S6r (Adaptive Holding Proof Reuse under recorded honest queries):
    `≤ starkSimExt + keccakColl`. -/
theorem s6r_adaptive_holding_reuse (A : CryptoAssumptions) (exp : S6rAdaptiveExperiment A) :
    exp.reuseProb ≤ s6rAdaptiveBound A :=
  Adv.le_trans exp.decompose (Adv.add_le_add exp.simExtBound exp.bindingCollBound)

/-! ### A1: Policy Action Outer Debit -/

def actionCalldataInput (calldata : List Nat) : TaggedInput :=
  ⟨Pins.tagActionCalldata, calldata.length :: calldata⟩

/-- Constructive A1 calldata binding: distinct calldata bytes that produce
    the same `ghost/action-calldata/v1` hash yield an explicit Keccak collision. -/
def a1_calldata_collision (H : TaggedInput → Nat)
    (c1 c2 : List Nat) (hdiff : c1 ≠ c2)
    (hsame : H (actionCalldataInput c1) = H (actionCalldataInput c2)) :
    HashCollision H :=
  tagged_distinct_payload_collision H
    (actionCalldataInput c1) (actionCalldataInput c2)
    (by
      intro hpay
      simp only [actionCalldataInput, List.cons.injEq] at hpay
      exact hdiff hpay.2)
    hsame

/-- Exact concrete bound for A1 (Policy Action Outer Debit):
    `starkSimExt + keccakPre + keccakColl`. -/
def a1Bound (A : CryptoAssumptions) : Adv :=
  A.starkSimExt + A.keccakPre + A.keccakColl

/-- A1 experiment: words-only attacker (holding 24 words, decrypted capsule,
    public slot, and `(action_tag, action_salt)` pairs, WITHOUT secret
    `stop_root`) forging a fresh unauthorized `0x54` policy action outer debit. -/
structure A1Experiment (A : CryptoAssumptions) where
  game0 : Adv
  game1 : Adv
  actionPreimageProb : Adv
  calldataCollProb : Adv
  hopSimExt : Adv.dist game0 game1 ≤ A.starkSimExt
  game1Decompose : game1 ≤ actionPreimageProb + calldataCollProb
  preimageBound : actionPreimageProb ≤ A.keccakPre
  collBound : calldataCollProb ≤ A.keccakColl

/-- A1 (Policy Action Outer Debit): a words-only attacker without `stop_root`
    cannot forge an unauthorized outer debit except with probability
    `≤ starkSimExt + keccakPre + keccakColl`. -/
theorem a1_policy_action_outer_debit (A : CryptoAssumptions) (exp : A1Experiment A) :
    exp.game0 ≤ a1Bound A := by
  have hp0 : exp.game0 ≤ exp.game1 + Adv.dist exp.game0 exp.game1 :=
    Adv.le_add_dist exp.game0 exp.game1
  have hp1 : exp.game1 ≤ A.keccakPre + A.keccakColl :=
    Adv.le_trans exp.game1Decompose (Adv.add_le_add exp.preimageBound exp.collBound)
  have hsum : exp.game1 + Adv.dist exp.game0 exp.game1 ≤
      (A.keccakPre + A.keccakColl) + A.starkSimExt :=
    Adv.add_le_add hp1 exp.hopSimExt
  have hcomm : Adv.eqv ((A.keccakPre + A.keccakColl) + A.starkSimExt)
      (A.starkSimExt + (A.keccakPre + A.keccakColl)) :=
    Adv.add_comm_eqv _ _
  have hassoc : Adv.eqv (A.starkSimExt + (A.keccakPre + A.keccakColl)) (a1Bound A) :=
    Adv.eqv_symm (Adv.add_assoc_eqv A.starkSimExt A.keccakPre A.keccakColl)
  exact Adv.le_trans (Adv.le_trans hp0 hsum) (Adv.le_of_eqv (Adv.eqv_trans hcomm hassoc))

/-! ### A2: Guard Release & Cancel -/

/-- Guard escrow slot state (spec 10, section 12). -/
structure GuardSlot where
  openHeight : Nat
  openTime : Nat
  remaining : Nat
  dest : Nat
  isOpen : Bool
deriving DecidableEq, Repr

/-- Exact Guard `release(marker)` admission predicate:
    slot must be open, positive remaining balance, BOTH the 8,640-block floor
    AND the 259,200-second floor met, exact stored destination, exact full
    remaining balance. -/
def guardReleaseValid (slot : GuardSlot)
    (blockHeight blockTime payAmount payDest : Nat) : Bool :=
  slot.isOpen &&
  decide (0 < slot.remaining) &&
  decide (slot.openHeight + Pins.guardHoldBlocks ≤ blockHeight) &&
  decide (slot.openTime + Pins.guardHoldSeconds ≤ blockTime) &&
  decide (payDest = slot.dest) &&
  decide (payAmount = slot.remaining)

/-- Post-state of a Guard slot after a valid release or cancel. -/
def guardCloseSlot (slot : GuardSlot) : GuardSlot :=
  { slot with isOpen := false, remaining := 0 }

/-- A2 (Guard Release Enforcement): every accepted Guard release enforces the
    8,640-block floor, the 259,200-second floor, exact stored destination, exact
    full remaining payout, and slot closure. -/
theorem a2_guard_release_enforced (slot : GuardSlot)
    (blockHeight blockTime payAmount payDest : Nat)
    (hok : guardReleaseValid slot blockHeight blockTime payAmount payDest = true) :
    slot.isOpen = true ∧
    0 < slot.remaining ∧
    slot.openHeight + 8640 ≤ blockHeight ∧
    slot.openTime + 259200 ≤ blockTime ∧
    payDest = slot.dest ∧
    payAmount = slot.remaining ∧
    (guardCloseSlot slot).isOpen = false ∧
    (guardCloseSlot slot).remaining = 0 := by
  simp only [guardReleaseValid, Bool.and_eq_true, decide_eq_true_eq,
    Pins.guardHoldBlocks, Pins.guardHoldSeconds] at hok
  obtain ⟨⟨⟨⟨⟨hopen, hpos⟩, hblk⟩, htime⟩, hdest⟩, hamt⟩ := hok
  exact ⟨hopen, hpos, hblk, htime, hdest, hamt, rfl, rfl⟩

/-- Meeting only the 8,640-block floor without the 259,200-second floor is
    always rejected. -/
theorem a2_blocks_alone_insufficient (slot : GuardSlot)
    (blockHeight blockTime payAmount payDest : Nat)
    (htooEarly : blockTime < slot.openTime + 259200) :
    guardReleaseValid slot blockHeight blockTime payAmount payDest = false := by
  by_cases h : guardReleaseValid slot blockHeight blockTime payAmount payDest = true
  · have htime := (a2_guard_release_enforced slot blockHeight blockTime payAmount payDest h).2.2.2.1
    omega
  · cases hval : guardReleaseValid slot blockHeight blockTime payAmount payDest
    · rfl
    · exact absurd hval h

/-- Meeting only the 259,200-second floor without the 8,640-block floor is
    always rejected. -/
theorem a2_seconds_alone_insufficient (slot : GuardSlot)
    (blockHeight blockTime payAmount payDest : Nat)
    (htooEarly : blockHeight < slot.openHeight + 8640) :
    guardReleaseValid slot blockHeight blockTime payAmount payDest = false := by
  by_cases h : guardReleaseValid slot blockHeight blockTime payAmount payDest = true
  · have hblk := (a2_guard_release_enforced slot blockHeight blockTime payAmount payDest h).2.2.1
    omega
  · cases hval : guardReleaseValid slot blockHeight blockTime payAmount payDest
    · rfl
    · exact absurd hval h

/-- Exact Guard `cancel` admission predicate: must execute inside a running
    `0x54` policy action for this Guard, with a valid debit leaving a strictly
    positive post-debit balance, and must recommit that exact post-debit balance. -/
def guardCancelValid (slot : GuardSlot) (inAction : Bool)
    (actionDebit recommitAmount : Nat) : Bool :=
  inAction &&
  slot.isOpen &&
  decide (actionDebit ≤ slot.remaining) &&
  decide (0 < slot.remaining - actionDebit) &&
  decide (recommitAmount = slot.remaining - actionDebit)

/-- A2 (Guard Cancel Enforcement): every accepted Guard cancel requires a
    running verified action, enforces exact post-debit recommit
    (`recommitAmount = slot.remaining - actionDebit > 0`), and closes the slot. -/
theorem a2_guard_cancel_enforced (slot : GuardSlot) (inAction : Bool)
    (actionDebit recommitAmount : Nat)
    (hok : guardCancelValid slot inAction actionDebit recommitAmount = true) :
    inAction = true ∧
    slot.isOpen = true ∧
    actionDebit ≤ slot.remaining ∧
    0 < slot.remaining - actionDebit ∧
    recommitAmount = slot.remaining - actionDebit ∧
    (guardCloseSlot slot).isOpen = false ∧
    (guardCloseSlot slot).remaining = 0 := by
  simp only [guardCancelValid, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hact, hopen⟩, hdeb⟩, hpos⟩, hrec⟩ := hok
  exact ⟨hact, hopen, hdeb, hpos, hrec, rfl, rfl⟩

/-- Combined A1 + A2 corollary: because Guard `cancel` requires a running
    `0x54` action (`inAction = true`), a words-only attacker without `stop_root`
    cannot trigger an unauthorized cancel except within the A1 outer-debit bound
    `starkSimExt + keccakPre + keccakColl`. -/
structure A2WordsOnlyCancelExp (A : CryptoAssumptions) where
  cancelForgeProb : Adv
  actionExp : A1Experiment A
  cancelNeedsAction : cancelForgeProb ≤ actionExp.game0

theorem a2_words_only_cancel_bound (A : CryptoAssumptions)
    (exp : A2WordsOnlyCancelExp A) :
    exp.cancelForgeProb ≤ a1Bound A :=
  Adv.le_trans exp.cancelNeedsAction (a1_policy_action_outer_debit A exp.actionExp)

end Ghost.Security.DataPolicy

#print axioms Ghost.Security.DataPolicy.s6_content_fingerprint_binding
#print axioms Ghost.Security.DataPolicy.ordered_gap_excludes_member
#print axioms Ghost.Security.DataPolicy.s6_holding_unspentness
#print axioms Ghost.Security.DataPolicy.s6_holding_requires_41_collisions
#print axioms Ghost.Security.DataPolicy.s6r_context_change_collision
#print axioms Ghost.Security.DataPolicy.s6r_holding_proof_reuse
#print axioms Ghost.Security.DataPolicy.s6r_adaptive_holding_reuse
#print axioms Ghost.Security.DataPolicy.a1_calldata_collision
#print axioms Ghost.Security.DataPolicy.a1_policy_action_outer_debit
#print axioms Ghost.Security.DataPolicy.a2_guard_release_enforced
#print axioms Ghost.Security.DataPolicy.a2_blocks_alone_insufficient
#print axioms Ghost.Security.DataPolicy.a2_seconds_alone_insufficient
#print axioms Ghost.Security.DataPolicy.a2_guard_cancel_enforced
#print axioms Ghost.Security.DataPolicy.a2_words_only_cancel_bound
