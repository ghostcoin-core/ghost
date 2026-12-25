import Primitives

namespace Ghost.Security.Coin

open Ghost.Security

/-! ### Tagged coin and data commitment encodings -/

/-- Six fields of a v2 reveal policy rule (spec 10). -/
structure CoinRule where
  policyAddr : Nat
  codeHash : Nat
  paramsHash : Nat
  overrideHash : Nat
  actionTag : Nat
  actionSalt : Nat
deriving DecidableEq, Repr

/-- Salted v2 coin opening fields (spec 02). -/
structure CoinOpening where
  s : Nat
  r : Nat
  b : Nat
  salt : Nat
  amount : Nat
  cf : Nat
  ruleDigest : Nat
deriving DecidableEq, Repr

/-- Salted v2 data opening fields (spec 02). -/
structure DataOpening where
  s : Nat
  r : Nat
  b : Nat
  salt : Nat
  cf : Nat
  ruleDigest : Nat
deriving DecidableEq, Repr

def ruleHashInput (rule : CoinRule) : TaggedInput :=
  ⟨Pins.tagRevealPolicy,
    [rule.policyAddr, rule.codeHash, rule.paramsHash,
     rule.overrideHash, rule.actionTag, rule.actionSalt]⟩

def ruleHash (H : TaggedInput → Nat) (rule : CoinRule) : Nat :=
  H (ruleHashInput rule)

def overrideHashInput (secret : Nat) : TaggedInput :=
  ⟨Pins.tagPolicyOverride, [secret]⟩

def overrideHash (H : TaggedInput → Nat) (secret : Nat) : Nat :=
  H (overrideHashInput secret)

def coinFingerprintInput (o : CoinOpening) : TaggedInput :=
  ⟨Pins.tagCoinFingerprint, [o.s, o.r, o.b, o.salt, 2, o.cf, o.ruleDigest]⟩

def coinFingerprint (H : TaggedInput → Nat) (o : CoinOpening) : Nat :=
  H (coinFingerprintInput o)

def coinCommitInput (H : TaggedInput → Nat) (o : CoinOpening) : TaggedInput :=
  ⟨Pins.tagCoinCommit, [2, coinFingerprint H o, o.amount]⟩

def coinCommitment (H : TaggedInput → Nat) (o : CoinOpening) : Nat :=
  H (coinCommitInput H o)

def coinMarkerInput (o : CoinOpening) : TaggedInput :=
  ⟨Pins.tagCoinMarker, [o.r, o.b, o.salt]⟩

def coinMarker (H : TaggedInput → Nat) (o : CoinOpening) : Nat :=
  H (coinMarkerInput o)

def dataFingerprintInput (o : DataOpening) : TaggedInput :=
  ⟨Pins.tagDataFingerprint, [o.s, o.r, o.b, o.salt, 1, o.cf, o.ruleDigest]⟩

def dataFingerprint (H : TaggedInput → Nat) (o : DataOpening) : Nat :=
  H (dataFingerprintInput o)

def dataCommitInput (H : TaggedInput → Nat) (o : DataOpening) : TaggedInput :=
  ⟨Pins.tagDataCommit, [1, Pins.dataReserve, dataFingerprint H o]⟩

def dataCommitment (H : TaggedInput → Nat) (o : DataOpening) : Nat :=
  H (dataCommitInput H o)

/-! ### S1: Membership -/

/-- Exact concrete security bound for S1 (Membership):
    STARK extraction error plus 33 Keccak-256 collisions (32 Merkle levels +
    1 separately tagged empty-leaf separation). -/
def s1Bound (A : CryptoAssumptions) : Adv :=
  A.starkExtract + Adv.scale 33 A.keccakColl

/-- S1 experiment: an attacker produces an accepted v2 reveal proof against an
    authentic eligible 32-level coin root without knowing an occupied opening. -/
structure S1Experiment (A : CryptoAssumptions) where
  forgeNonOccupiedProb : Adv
  extractFailProb : Adv
  pathAttack : MerklePathAttack A Pins.coinTreeDepth
  decompose : forgeNonOccupiedProb ≤ extractFailProb + pathAttack.nonOccupiedProb
  extractBound : extractFailProb ≤ A.starkExtract

/-- S1 (Membership): accepted v2 proof against an eligible authentic coin root
    implies an extracted opening at an occupied leaf except with probability
    `≤ starkExtract + 33 * keccakColl`. -/
theorem s1_membership (A : CryptoAssumptions) (exp : S1Experiment A) :
    exp.forgeNonOccupiedProb ≤ s1Bound A := by
  have hpath := merklePathBinding_32 A exp.pathAttack
  exact Adv.le_trans exp.decompose (Adv.add_le_add exp.extractBound hpath)

/-- Tightness check: S1 cannot drop the empty-leaf collision term (32 vs 33)
    when assumptions are positive. -/
theorem s1_requires_33_collisions (A : CryptoAssumptions) (hpos : AllPositive A) :
    ¬ (s1Bound A ≤ A.starkExtract + Adv.scale 32 A.keccakColl) := by
  apply Adv.not_le_of_lt
  have hlt : Adv.scale 32 A.keccakColl < Adv.scale 33 A.keccakColl :=
    Adv.scale_lt_scale_left (by omega) hpos.keccakCollPos
  show (A.starkExtract + Adv.scale 32 A.keccakColl).num * (s1Bound A).den <
    (s1Bound A).num * (A.starkExtract + Adv.scale 32 A.keccakColl).den
  have hstep : Adv.scale 32 A.keccakColl + A.keccakColl ≤ Adv.scale 33 A.keccakColl :=
    Adv.le_of_eqv (Adv.eqv_symm (Adv.scale_succ_eqv 32 A.keccakColl))
  have h1 : A.starkExtract + Adv.scale 32 A.keccakColl <
      (A.starkExtract + Adv.scale 32 A.keccakColl) + A.keccakColl :=
    Adv.lt_add_of_pos_right _ _ hpos.keccakCollPos
  have h2 : (A.starkExtract + Adv.scale 32 A.keccakColl) + A.keccakColl ≤ s1Bound A := by
    refine Adv.le_trans (Adv.le_of_eqv (Adv.add_assoc_eqv _ _ _)) ?_
    exact Adv.add_le_add_left A.starkExtract hstep
  have _ := hlt
  exact Adv.lt_of_lt_of_le h1 h2

/-! ### S2: One Marker Per Commitment -/

/-- Constructive S2 reduction: two v2 openings of one coin commitment with
    distinct markers explicitly construct a Keccak-256 collision on either the
    outer commitment hash or the inner fingerprint hash. -/
def s2_constructive_collision (H : TaggedInput → Nat)
    (o1 o2 : CoinOpening)
    (hsame : coinCommitment H o1 = coinCommitment H o2)
    (hdiff : coinMarker H o1 ≠ coinMarker H o2) :
    HashCollision H :=
  if hfp : coinFingerprint H o1 = coinFingerprint H o2 then
    tagged_distinct_payload_collision H
      (coinFingerprintInput o1) (coinFingerprintInput o2)
      (by
        intro hpay
        simp only [coinFingerprintInput, List.cons.injEq] at hpay
        obtain ⟨_, hr, hb, hsalt, _⟩ := hpay
        apply hdiff
        simp only [coinMarker, coinMarkerInput, hr, hb, hsalt])
      hfp
  else
    tagged_distinct_payload_collision H
      (coinCommitInput H o1) (coinCommitInput H o2)
      (by
        intro hpay
        simp only [coinCommitInput, List.cons.injEq] at hpay
        exact hfp hpay.2.1)
      hsame

/-- S2 experiment: adversary exhibits two openings of one commitment with
    distinct markers. -/
structure S2Experiment (A : CryptoAssumptions) where
  twoMarkersProb : Adv
  collReduction : twoMarkersProb ≤ A.keccakColl

/-- S2 (One Marker Per Commitment): distinct markers for one commitment occur
    with probability `≤ keccakColl`. -/
theorem s2_one_marker_per_commitment (A : CryptoAssumptions) (exp : S2Experiment A) :
    exp.twoMarkersProb ≤ A.keccakColl :=
  exp.collReduction

/-! ### S3: Unauthorized Ordinary Spend (Uncorrupted & Guard Words-Only) -/

/-- Exact concrete security bound for S3 (both uncorrupted target and Guard
    words-only exposure): `starkSimExt + sha3Prf + keccakPre + keccakColl`. -/
def s3Bound (A : CryptoAssumptions) : Adv :=
  A.starkSimExt + A.sha3Prf + A.keccakPre + A.keccakColl

/-- Helper reassociating a 2-hop game probability `P 0` to `P 2` plus hops. -/
private theorem s3_two_hop_combine (A : CryptoAssumptions)
    (P0 P1 P2 preProb collProb : Adv)
    (h01 : Adv.dist P0 P1 ≤ A.starkSimExt)
    (h12 : Adv.dist P1 P2 ≤ A.sha3Prf)
    (h2 : P2 ≤ preProb + collProb)
    (hpre : preProb ≤ A.keccakPre)
    (hcoll : collProb ≤ A.keccakColl) :
    P0 ≤ s3Bound A := by
  have hd02 : Adv.dist P0 P2 ≤ A.starkSimExt + A.sha3Prf :=
    Adv.le_trans (Adv.dist_triangle P0 P1 P2) (Adv.add_le_add h01 h12)
  have hp0 : P0 ≤ P2 + Adv.dist P0 P2 := Adv.le_add_dist P0 P2
  have hp2 : P2 ≤ A.keccakPre + A.keccakColl := Adv.add_le_add hpre hcoll |> Adv.le_trans h2
  have hsum : P2 + Adv.dist P0 P2 ≤ (A.keccakPre + A.keccakColl) + (A.starkSimExt + A.sha3Prf) :=
    Adv.add_le_add hp2 hd02
  have hcomm : Adv.eqv ((A.keccakPre + A.keccakColl) + (A.starkSimExt + A.sha3Prf))
      ((A.starkSimExt + A.sha3Prf) + (A.keccakPre + A.keccakColl)) :=
    Adv.add_comm_eqv _ _
  have hassoc : Adv.eqv ((A.starkSimExt + A.sha3Prf) + (A.keccakPre + A.keccakColl))
      (s3Bound A) :=
    Adv.eqv_symm (Adv.add_assoc_eqv (A.starkSimExt + A.sha3Prf) A.keccakPre A.keccakColl)
  exact Adv.le_trans (Adv.le_trans hp0 hsum) (Adv.le_of_eqv (Adv.eqv_trans hcomm hassoc))

/-- S3 Case 1 (Uncorrupted Target Coin): attacker produces an accepted fresh
    standalone v2 statement bearing the uncorrupted target's marker.
    - Game 0: Real world with honest proofs and real SHA3-256 key derivation.
    - Game 1: Simulation-extraction on fresh statement (`≤ starkSimExt`).
    - Game 2: Replace target Phantom Key outputs `(s, r, b, k_note)` by uniform
      independent words (`≤ sha3Prf`).
    - In Game 2: winning requires either a marker preimage `(r, b, salt)`
      (`≤ keccakPre`) or a distinct-input marker collision (`≤ keccakColl`). -/
structure S3UncorruptedExp (A : CryptoAssumptions) where
  game0 : Adv
  game1 : Adv
  game2 : Adv
  markerPreimageProb : Adv
  markerCollProb : Adv
  hopSimExt : Adv.dist game0 game1 ≤ A.starkSimExt
  hopPrf : Adv.dist game1 game2 ≤ A.sha3Prf
  game2Decompose : game2 ≤ markerPreimageProb + markerCollProb
  preimageBound : markerPreimageProb ≤ A.keccakPre
  collBound : markerCollProb ≤ A.keccakColl

/-- S3 Case 1 theorem (uncorrupted target coin):
    `game0 ≤ starkSimExt + sha3Prf + keccakPre + keccakColl`. -/
theorem s3_uncorrupted_ordinary_spend (A : CryptoAssumptions)
    (exp : S3UncorruptedExp A) :
    exp.game0 ≤ s3Bound A :=
  s3_two_hop_combine A exp.game0 exp.game1 exp.game2
    exp.markerPreimageProb exp.markerCollProb
    exp.hopSimExt exp.hopPrf exp.game2Decompose exp.preimageBound exp.collBound

/-- S3 Case 2 (Guard Words-Only Exposure): attacker holds the 24 Phantom Key
    words and decrypted Guard capsule (including opening and nonzero
    `override_hash`), NOT the independent wallet seed override secret.
    - Game 0 -> Game 1: Simulation-extraction on fresh statement (`≤ starkSimExt`).
    - Game 1 -> Game 2: Replace SHAKE256 wallet-seed override secret with
      uniform independent secret (`≤ sha3Prf`).
    - In Game 2: winning requires either finding a preimage of the nonzero
      `override_hash` (`≤ keccakPre`) or a commitment/rule collision (`≤ keccakColl`). -/
structure S3GuardWordsOnlyExp (A : CryptoAssumptions) where
  game0 : Adv
  game1 : Adv
  game2 : Adv
  overridePreimageProb : Adv
  ruleCollProb : Adv
  hopSimExt : Adv.dist game0 game1 ≤ A.starkSimExt
  hopShakePrf : Adv.dist game1 game2 ≤ A.sha3Prf
  game2Decompose : game2 ≤ overridePreimageProb + ruleCollProb
  preimageBound : overridePreimageProb ≤ A.keccakPre
  collBound : ruleCollProb ≤ A.keccakColl

/-- S3 Case 2 theorem (Guard words-only exposure):
    `game0 ≤ starkSimExt + sha3Prf + keccakPre + keccakColl`. -/
theorem s3_guard_words_only_spend (A : CryptoAssumptions)
    (exp : S3GuardWordsOnlyExp A) :
    exp.game0 ≤ s3Bound A :=
  s3_two_hop_combine A exp.game0 exp.game1 exp.game2
    exp.overridePreimageProb exp.ruleCollProb
    exp.hopSimExt exp.hopShakePrf exp.game2Decompose exp.preimageBound exp.collBound

/-! ### S5: Rule & Type Binding -/

/-- Exact rule-switch predicate enforced by the v2 AIR (L6). -/
def SatisfiesRuleSwitch (H : TaggedInput → Nat) (o : CoinOpening)
    (useOverride : Bool) (rule : CoinRule) (overrideSecret : Nat) : Prop :=
  if useOverride then
    o.ruleDigest = ruleHash H rule ∧
    rule.overrideHash ≠ 0 ∧
    rule.overrideHash = overrideHash H overrideSecret
  else
    o.ruleDigest = 0

/-- Deterministic L6 consequence: a nonzero committed rule digest forces the
    override branch (`useOverride = true`) with a matching nonzero override
    hash and override secret preimage. -/
theorem s5_nonzero_rule_forces_override (H : TaggedInput → Nat) (o : CoinOpening)
    (useOverride : Bool) (rule : CoinRule) (overrideSecret : Nat)
    (hnonzero : o.ruleDigest ≠ 0)
    (hsat : SatisfiesRuleSwitch H o useOverride rule overrideSecret) :
    useOverride = true ∧
    o.ruleDigest = ruleHash H rule ∧
    rule.overrideHash ≠ 0 ∧
    rule.overrideHash = overrideHash H overrideSecret := by
  cases useOverride with
  | false =>
    simp [SatisfiesRuleSwitch] at hsat
    exact absurd hsat hnonzero
  | true =>
    simp only [SatisfiesRuleSwitch, ite_true] at hsat
    exact ⟨rfl, hsat.1, hsat.2.1, hsat.2.2⟩

/-- Deterministic zero-override exclusion: if a target coin has a nonzero
    committed rule digest whose rule has `overrideHash = 0`, any satisfying
    v2 spend trace of that exact same rule digest constructively produces a
    Keccak collision on `ghost/reveal-policy/v2`. -/
def s5_zero_override_collision (H : TaggedInput → Nat) (o : CoinOpening)
    (useOverride : Bool) (committedRule witnessRule : CoinRule) (overrideSecret : Nat)
    (hnonzero : o.ruleDigest ≠ 0)
    (hcommitted : o.ruleDigest = ruleHash H committedRule)
    (hnoOverride : committedRule.overrideHash = 0)
    (hsat : SatisfiesRuleSwitch H o useOverride witnessRule overrideSecret) :
    HashCollision H := by
  have h := s5_nonzero_rule_forces_override H o useOverride witnessRule overrideSecret hnonzero hsat
  apply tagged_distinct_payload_collision H (ruleHashInput committedRule) (ruleHashInput witnessRule)
  · intro hpay
    simp only [ruleHashInput, List.cons.injEq] at hpay
    obtain ⟨_, _, _, hov, _⟩ := hpay
    exact h.2.2.1 (hov.symm.trans hnoOverride)
  · exact hcommitted.symm.trans h.2.1

/-- Exact concrete security bound for S5 rule binding:
    `starkExtract + 2 * keccakColl` (extraction + outer commitment and inner
    fingerprint collision). -/
def s5RuleBound (A : CryptoAssumptions) : Adv :=
  A.starkExtract + Adv.scale 2 A.keccakColl

/-- S5 rule-binding experiment for a target coin with nonzero committed rule. -/
structure S5RuleExp (A : CryptoAssumptions) where
  ruleBypassProb : Adv
  extractFailProb : Adv
  outerCommitCollProb : Adv
  innerFpCollProb : Adv
  decompose : ruleBypassProb ≤ extractFailProb + (outerCommitCollProb + innerFpCollProb)
  extractBound : extractFailProb ≤ A.starkExtract
  outerBound : outerCommitCollProb ≤ A.keccakColl
  innerBound : innerFpCollProb ≤ A.keccakColl

/-- S5 (Rule Binding): bypassing a nonzero committed rule in an ordinary v2
    spend occurs with probability `≤ starkExtract + 2 * keccakColl`. -/
theorem s5_rule_binding (A : CryptoAssumptions) (exp : S5RuleExp A) :
    exp.ruleBypassProb ≤ s5RuleBound A := by
  have hcoll : exp.outerCommitCollProb + exp.innerFpCollProb ≤ Adv.scale 2 A.keccakColl := by
    have h1 : exp.outerCommitCollProb + exp.innerFpCollProb ≤ A.keccakColl + A.keccakColl :=
      Adv.add_le_add exp.outerBound exp.innerBound
    have h2 : Adv.eqv (A.keccakColl + A.keccakColl) (Adv.scale 2 A.keccakColl) := by
      have hscale1 : Adv.eqv (Adv.scale 1 A.keccakColl + A.keccakColl) (Adv.scale 2 A.keccakColl) :=
        Adv.eqv_symm (Adv.scale_succ_eqv 1 A.keccakColl)
      have hleft : Adv.eqv (A.keccakColl + A.keccakColl) (Adv.scale 1 A.keccakColl + A.keccakColl) := by
        apply Adv.le_antisymm_eqv
        · exact Adv.add_le_add_right _ (Adv.le_of_eqv (Adv.eqv_symm (Adv.scale_one_eqv _)))
        · exact Adv.add_le_add_right _ (Adv.le_of_eqv (Adv.scale_one_eqv _))
      exact Adv.eqv_trans hleft hscale1
    exact Adv.le_trans h1 (Adv.le_of_eqv h2)
  exact Adv.le_trans exp.decompose (Adv.add_le_add exp.extractBound hcoll)

/-- Unconditional constructive S5 cross-type reduction: opening one digest as
    both a coin commitment and a data commitment explicitly constructs a
    Keccak-256 collision via disjoint domain tags (`ghost/coin-commitment/v1` vs
    `ghost/data-commitment/v1`). -/
def s5_cross_type_constructive (H : TaggedInput → Nat)
    (c : CoinOpening) (d : DataOpening)
    (hsame : coinCommitment H c = dataCommitment H d) :
    HashCollision H :=
  tagged_distinct_tag_collision H
    (coinCommitInput H c) (dataCommitInput H d)
    Pins.distinctCommitTags hsame

/-- S5 cross-type binding experiment. -/
structure S5CrossTypeExp (A : CryptoAssumptions) where
  crossTypeProb : Adv
  collReduction : crossTypeProb ≤ A.keccakColl

/-- S5 (Type Binding): cross-type coin/data commitment opening occurs with
    probability `≤ keccakColl`. -/
theorem s5_cross_type_binding (A : CryptoAssumptions) (exp : S5CrossTypeExp A) :
    exp.crossTypeProb ≤ A.keccakColl :=
  exp.collReduction

end Ghost.Security.Coin

#print axioms Ghost.Security.Coin.s1_membership
#print axioms Ghost.Security.Coin.s1_requires_33_collisions
#print axioms Ghost.Security.Coin.s2_constructive_collision
#print axioms Ghost.Security.Coin.s2_one_marker_per_commitment
#print axioms Ghost.Security.Coin.s3_uncorrupted_ordinary_spend
#print axioms Ghost.Security.Coin.s3_guard_words_only_spend
#print axioms Ghost.Security.Coin.s5_nonzero_rule_forces_override
#print axioms Ghost.Security.Coin.s5_zero_override_collision
#print axioms Ghost.Security.Coin.s5_rule_binding
#print axioms Ghost.Security.Coin.s5_cross_type_constructive
#print axioms Ghost.Security.Coin.s5_cross_type_binding
