/- Recursive bundle union-bound accounting and open-obligation gate in exact
   rational/integer arithmetic (zero floating point). Proves:
   (a) A 256-bit Keccak commitment hash alone caps any bundle with positive
       residual error strictly below 128 classical bits (2^(-128) + eps > 2^(-128)).
   (b) A 9-element BabyBear Poseidon2 digest (p^9 > 2^278, collision > 139
       classical / > 92 quantum bits) avoids the 128-bit digest cap and leaves
       strict headroom, whereas an 8-element digest falls below 124 bits.
   (c) Union over N proofs shifts per-proof requirements by log2(N):
       - max design bundle: 3,500 + 110 + 1 + 1 = 3,612 proofs (2^11 < 3,612 < 2^12),
         reproducing both why per-proof 139-bit capping fails (<128), why the
         crate's double-halved quantum convention fails (<64), and why the
         uncapped query + single-digest union bound passes (<2^(-135) classical,
         <2^(-65) quantum);
       - stage-2 production bundle: 8 * 29 + 29 + 1 + 1 = 263 proofs (2^8 < 263 < 2^9).
   (d) The Whole-Bundle Proven Gate returns `true` iff ALL numerical bounds
       pass AND all 5 mathematical obligations from docs/scale/bundle-security.md
       are explicitly discharged — proving it stays `false` today. -/
import StarkParams
import BabyBearField
import SecurityGate

namespace Ghost.StarkMath

namespace Bundle

/-! ### Exact Non-Negative Rational Arithmetic (Zero Floats) -/

structure QNonneg where
  num : Nat
  den : Nat
  den_pos : 0 < den
deriving Repr

namespace QNonneg

def add (a b : QNonneg) : QNonneg :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def scaleNat (n : Nat) (a : QNonneg) : QNonneg :=
  ⟨n * a.num, a.den, a.den_pos⟩

def pow2Inv (k : Nat) : QNonneg :=
  ⟨1, 2 ^ k, Nat.pow_pos (by omega : 0 < 2)⟩

def le (a b : QNonneg) : Prop :=
  a.num * b.den ≤ b.num * a.den

def lt (a b : QNonneg) : Prop :=
  a.num * b.den < b.num * a.den

instance : Decidable (le a b) := inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance : Decidable (lt a b) := inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

theorem lt_imp_le {a b : QNonneg} (h : lt a b) : le a b :=
  Nat.le_of_lt h

theorem lt_trans {a b c : QNonneg} (h1 : lt a b) (h2 : lt b c) : lt a c := by
  unfold lt at h1 h2 ⊢
  have hmul : a.num * b.den * c.den < b.num * a.den * c.den :=
    Nat.mul_lt_mul_of_pos_right h1 c.den_pos
  have hmul2 : b.num * c.den * a.den < c.num * b.den * a.den :=
    Nat.mul_lt_mul_of_pos_right h2 a.den_pos
  have hmid : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  rw [hmid] at hmul
  have hcomb : a.num * b.den * c.den < c.num * b.den * a.den := Nat.lt_trans hmul hmul2
  have hl : a.num * b.den * c.den = b.den * (a.num * c.den) := by
    rw [Nat.mul_comm a.num b.den, Nat.mul_assoc]
  have hr : c.num * b.den * a.den = b.den * (c.num * a.den) := by
    rw [Nat.mul_comm c.num b.den, Nat.mul_assoc]
  rw [hl, hr] at hcomb
  exact Nat.lt_of_mul_lt_mul_left hcomb

theorem pow2Inv_strict_antitone {a b : Nat} (h : a < b) : lt (pow2Inv b) (pow2Inv a) := by
  unfold lt pow2Inv
  simp only [Nat.one_mul]
  exact Nat.pow_lt_pow_right (by omega : 1 < 2) h

end QNonneg

/-! ### (a) 256-Bit Keccak Commitment Hash Caps Any Bundle Below 128 Classical Bits -/

theorem keccak256_collision_bits_eq : DIGEST_BITS / 2 = COLLISION_RESISTANCE_BITS := by
  decide

/-- For ANY positive residual error eps > 0, `2^(-128) + eps > 2^(-128)` strictly.
    Hence a 256-bit digest alone caps any multi-proof (or single-proof) union
    bound strictly below 128 classical bits. -/
theorem keccak256_bundle_exceeds_target (ε : QNonneg) (hpos : 0 < ε.num) :
    QNonneg.lt (QNonneg.pow2Inv TARGET_PROVEN_BITS)
               (QNonneg.add (QNonneg.pow2Inv TARGET_PROVEN_BITS) ε) := by
  unfold QNonneg.lt QNonneg.add QNonneg.pow2Inv
  simp only [Nat.one_mul]
  have h1 : 2 ^ TARGET_PROVEN_BITS * ε.den <
      (ε.den + ε.num * 2 ^ TARGET_PROVEN_BITS) * 2 ^ TARGET_PROVEN_BITS := by
    rw [Nat.add_mul, Nat.mul_comm ε.den (2 ^ TARGET_PROVEN_BITS)]
    have hterm : 0 < ε.num * 2 ^ TARGET_PROVEN_BITS * 2 ^ TARGET_PROVEN_BITS :=
      Nat.mul_pos (Nat.mul_pos hpos (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
    omega
  exact h1

/-- Concrete corollary: adding N >= 1 proof query terms of any bit level b
    to a 256-bit Keccak digest strictly exceeds 2^(-128). -/
theorem keccak256_multi_proof_exceeds_target (N b : Nat) (hN : 0 < N) :
    QNonneg.lt (QNonneg.pow2Inv TARGET_PROVEN_BITS)
               (QNonneg.add (QNonneg.pow2Inv TARGET_PROVEN_BITS)
                            (QNonneg.scaleNat N (QNonneg.pow2Inv b))) := by
  apply keccak256_bundle_exceeds_target
  change 0 < N * 1
  omega

/-! ### (b) 9-Element BabyBear Poseidon2 Digest Avoids the 128-Bit Digest Cap -/

theorem poseidon2_sponge_partition :
    SCALE_SPONGE_RATE + SCALE_SPONGE_CAPACITY = SCALE_POSEIDON2_WIDTH := by
  decide

/-- Exact BabyBear 9-element digest space: `2^278 < p^9 < 2^279`. -/
theorem poseidon2_digest9_space_bounds :
    BABYBEAR_ORDER ^ SCALE_DIGEST_ELEMS > 2 ^ 278 ∧
    BABYBEAR_ORDER ^ SCALE_DIGEST_ELEMS < 2 ^ 279 := by
  rw [← Security.fastPow_spec 2 278, ← Security.fastPow_spec 2 279]
  decide

/-- Classical birthday collision bound: `p^9 > (2^139)^2`, so `1/sqrt(p^9) < 2^(-139)`,
    giving strictly more than 139 classical collision bits (>11 bits above 128). -/
theorem poseidon2_digest9_classical_collision :
    BABYBEAR_ORDER ^ SCALE_DIGEST_ELEMS > (2 ^ 139) ^ 2 := by
  decide

/-- Quantum hash bound (`t^3 / |H|`): `p^9 > (2^92)^3`, so `(p^9)^(1/3) > 2^92`,
    giving strictly more than 92 quantum bits (>28 bits above 64). -/
theorem poseidon2_digest9_quantum_hash :
    BABYBEAR_ORDER ^ SCALE_DIGEST_ELEMS > (2 ^ 92) ^ 3 := by
  decide

/-- Contrast with an 8-element digest (proofs/src/scale.rs `digest8` rejection test):
    `p^8 < (2^124)^2`, so 8 elements provide strictly fewer than 124 classical collision bits. -/
theorem poseidon2_digest8_below_124 :
    BABYBEAR_ORDER ^ (SCALE_DIGEST_ELEMS - 1) < (2 ^ 124) ^ 2 := by
  decide

/-- Headroom theorem: a 9-element Poseidon2 digest (`<= 2^(-139)`) combines
    with up to `2^(-129)` of query/algebraic error and stays strictly below `2^(-128)`. -/
theorem poseidon2_digest9_headroom :
    QNonneg.lt (QNonneg.add (QNonneg.pow2Inv 139) (QNonneg.pow2Inv 129))
               (QNonneg.pow2Inv 128) := by
  change (1 * 2 ^ 129 + 1 * 2 ^ 139) * 2 ^ 128 < 1 * (2 ^ 139 * 2 ^ 129)
  rw [← Security.fastPow_spec 2 139, ← Security.fastPow_spec 2 129, ← Security.fastPow_spec 2 128]
  decide

/-! ### (c) Exact Union-Bound Shift Over N Proofs -/

/-- General union-bound loss lower bound: if `2^k < N`, then combining N equal
    proofs each of error `2^(-b)` yields total error strictly larger than `2^(-(b - k))`
    (so union over N proofs costs strictly more than k bits). -/
theorem union_shift_lower (N k b : Nat) (hN : 2 ^ k < N) (hkb : k ≤ b) :
    QNonneg.lt (QNonneg.pow2Inv (b - k)) (QNonneg.scaleNat N (QNonneg.pow2Inv b)) := by
  unfold QNonneg.lt QNonneg.scaleNat QNonneg.pow2Inv
  simp only [Nat.one_mul, Nat.mul_one]
  have hpow : 2 ^ b = 2 ^ k * 2 ^ (b - k) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hkb]
  rw [hpow]
  exact Nat.mul_lt_mul_of_pos_right hN (Nat.pow_pos (by omega))

/-- General union-bound sufficiency: if `N <= 2^m` and each proof achieves at
    least `target + m` bits (`b >= target + m`), then `N * 2^(-b) <= 2^(-target)`. -/
theorem union_shift_upper (N m b target : Nat) (hN : N ≤ 2 ^ m) (hb : target + m ≤ b) :
    QNonneg.le (QNonneg.scaleNat N (QNonneg.pow2Inv b)) (QNonneg.pow2Inv target) := by
  unfold QNonneg.le QNonneg.scaleNat QNonneg.pow2Inv
  simp only [Nat.one_mul, Nat.mul_one]
  calc N * 2 ^ target ≤ 2 ^ m * 2 ^ target := Nat.mul_le_mul_right _ hN
    _ = 2 ^ (target + m) := by rw [Nat.mul_comm, ← Nat.pow_add]
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb

theorem max_bundle_proof_count :
    MAX_BUNDLE_LEAVES + MAX_BUNDLE_BATCHES + MAX_BUNDLE_ROOTS + MAX_BUNDLE_SHRINKS =
    MAX_BUNDLE_TOTAL_PROOFS := by
  decide

/-- Max design bundle (3,612 proofs) sits strictly between 2^11 and 2^12, so the
    union bound costs strictly more than 11 bits and less than 12 bits. -/
theorem max_bundle_log_bounds :
    2 ^ 11 < MAX_BUNDLE_TOTAL_PROOFS ∧ MAX_BUNDLE_TOTAL_PROOFS < 2 ^ 12 := by
  decide

theorem stage2_bundle_proof_count :
    STAGE2_REVEALS_PER_BATCH * STAGE2_BATCHES_PER_ROOT +
    STAGE2_BATCHES_PER_ROOT + 1 + 1 = STAGE2_TOTAL_PROOFS := by
  decide

/-- Stage-2 production bundle (263 proofs: 232 reveals, 29 batches, 1 root, 1 shrink)
    sits strictly between 2^8 and 2^9 (costs >8 and <9 bits). -/
theorem stage2_bundle_log_bounds :
    2 ^ 8 < STAGE2_TOTAL_PROOFS ∧ STAGE2_TOTAL_PROOFS < 2 ^ 9 := by
  decide

/-- Why charging the 139-bit digest collision cap to every proof fails over 3,612
    proofs (reproducing docs/scale/bundle-security.md: 127.18 < 128 classical):
    `3612 * 2^(-139) > 2^(-128)`. -/
theorem max_bundle_capped_139_fails :
    QNonneg.lt (QNonneg.pow2Inv TARGET_PROVEN_BITS)
               (QNonneg.scaleNat MAX_BUNDLE_TOTAL_PROOFS
                 (QNonneg.pow2Inv SCALE_COLLISION_RESISTANCE_BITS)) := by
  have h := union_shift_lower MAX_BUNDLE_TOTAL_PROOFS 11 SCALE_COLLISION_RESISTANCE_BITS
    max_bundle_log_bounds.1 (by decide)
  exact h

/-- The common exponent covers all four tiers and the digest. -/
abbrev validBundleScale (bLeaf bBatch bRoot bShrink bDigest baseExp : Nat) : Prop :=
  bLeaf ≤ baseExp ∧ bBatch ≤ baseExp ∧ bRoot ≤ baseExp ∧ bShrink ≤ baseExp ∧ bDigest ≤ baseExp

example : ¬ validBundleScale 0 0 0 0 2 1 := by decide

/-- Numerator of the whole-bundle sum over `2^baseExp` when `validBundleScale` holds.
    Otherwise natural subtraction clamps negative exponent differences to zero. -/
def scaledBundleSum (nLeaf bLeaf nBatch bBatch nRoot bRoot nShrink bShrink bDigest baseExp : Nat) : Nat :=
  nLeaf * 2 ^ (baseExp - bLeaf) +
  nBatch * 2 ^ (baseExp - bBatch) +
  nRoot * 2 ^ (baseExp - bRoot) +
  nShrink * 2 ^ (baseExp - bShrink) +
  2 ^ (baseExp - bDigest)

/-- Exact max-bundle classical query + single-digest union bound using the
    conservatively integer-floored BCIKS m=16 bounds (147 for leaf/batch/root,
    145 for shrink, 139 for 9-element Poseidon2 digest):
    total error is strictly below `2^(-135)` (and hence strictly below `2^(-128)`). -/
theorem max_bundle_numerical_classical_ok :
    scaledBundleSum MAX_BUNDLE_LEAVES 147 MAX_BUNDLE_BATCHES 147
      MAX_BUNDLE_ROOTS 147 MAX_BUNDLE_SHRINKS 145 139 147 < 2 ^ (147 - 135) ∧
    135 > TARGET_PROVEN_BITS := by
  decide

/-- Exact max-bundle quantum query + single-digest union bound using the
    conservatively integer-floored BCIKS m=16 bounds (77 for leaf/batch/root,
    76 for shrink, 92 for 9-element Poseidon2 digest):
    total error is strictly below `2^(-65)` (and hence strictly below `2^(-64)`). -/
theorem max_bundle_numerical_quantum_ok :
    scaledBundleSum MAX_BUNDLE_LEAVES 77 MAX_BUNDLE_BATCHES 77
      MAX_BUNDLE_ROOTS 77 MAX_BUNDLE_SHRINKS 76 92 92 < 2 ^ (92 - 65) ∧
    65 > TARGET_QUANTUM_BITS := by
  decide

/-- Why the crate's double-halving quantum convention (`75` bits per leaf/batch/root,
    `73` for shrink, `92` for digest) fails over 3,612 proofs (reproducing
    docs/scale/bundle-security.md: 63.18 < 64 quantum):
    total error strictly exceeds `2^(-64)`. -/
theorem max_bundle_crate_quantum_fails :
    scaledBundleSum MAX_BUNDLE_LEAVES 75 MAX_BUNDLE_BATCHES 75
      MAX_BUNDLE_ROOTS 75 MAX_BUNDLE_SHRINKS 73 92 92 > 2 ^ (92 - TARGET_QUANTUM_BITS) := by
  decide

/-- Stage-2 production bundle (263 proofs) classical & quantum numerical union bounds:
    strictly below `2^(-137)` classical (`> 128`) and `2^(-68)` quantum (`> 64`). -/
theorem stage2_bundle_numerical_ok :
    scaledBundleSum (STAGE2_REVEALS_PER_BATCH * STAGE2_BATCHES_PER_ROOT) 147
      STAGE2_BATCHES_PER_ROOT 147 1 147 1 145 139 147 < 2 ^ (147 - 137) ∧
    scaledBundleSum (STAGE2_REVEALS_PER_BATCH * STAGE2_BATCHES_PER_ROOT) 77
      STAGE2_BATCHES_PER_ROOT 77 1 77 1 76 92 92 < 2 ^ (92 - 68) := by
  decide

/-! ### (d) Whole-Bundle Proven Gate & 5 Mathematical Obligations -/

/-- The five open mathematical proof obligations recorded in
    docs/scale/bundle-security.md ("Proof obligations"). `true` means
    explicitly discharged with a verified theorem; `false` means open. -/
structure BundleObligations where
  recursionInQrom : Bool
  threeLayerExtraction : Bool
  plonky3RoundByRound : Bool
  citedTheoremNumbers : Bool
  poseidon2Cryptanalysis : Bool
deriving DecidableEq, Repr

def allObligationsDischarged (o : BundleObligations) : Bool :=
  o.recursionInQrom &&
  o.threeLayerExtraction &&
  o.plonky3RoundByRound &&
  o.citedTheoremNumbers &&
  o.poseidon2Cryptanalysis

def openObligationCount (o : BundleObligations) : Nat :=
  (if o.recursionInQrom then 0 else 1) +
  (if o.threeLayerExtraction then 0 else 1) +
  (if o.plonky3RoundByRound then 0 else 1) +
  (if o.citedTheoremNumbers then 0 else 1) +
  (if o.poseidon2Cryptanalysis then 0 else 1)

/-- Current obligation status extracted directly from docs/scale/bundle-security.md. -/
def currentObligations : BundleObligations :=
  ⟨!OB_RECURSION_IN_QROM_OPEN,
   !OB_THREE_LAYER_EXTRACTION_OPEN,
   !OB_PLONKY3_ROUND_BY_ROUND_OPEN,
   !OB_CITED_THEOREM_NUMBERS_OPEN,
   !OB_POSEIDON2_CRYPTANALYSIS_OPEN⟩

structure BundleGateInput where
  numericalClassicalOk : Bool
  numericalQuantumOk : Bool
  obligations : BundleObligations
deriving DecidableEq, Repr

/-- The Whole-Bundle Proven Gate: returns `true` if and only if BOTH numerical
    union bounds pass AND all five mathematical obligations are discharged. -/
def wholeBundleProven (g : BundleGateInput) : Bool :=
  g.numericalClassicalOk && g.numericalQuantumOk && allObligationsDischarged g.obligations

def currentBundleGate : BundleGateInput :=
  ⟨decide (scaledBundleSum MAX_BUNDLE_LEAVES 147 MAX_BUNDLE_BATCHES 147
             MAX_BUNDLE_ROOTS 147 MAX_BUNDLE_SHRINKS 145 139 147 < 2 ^ (147 - TARGET_PROVEN_BITS)),
   decide (scaledBundleSum MAX_BUNDLE_LEAVES 77 MAX_BUNDLE_BATCHES 77
             MAX_BUNDLE_ROOTS 77 MAX_BUNDLE_SHRINKS 76 92 92 < 2 ^ (92 - TARGET_QUANTUM_BITS)),
   currentObligations⟩

theorem wholeBundleProven_iff (g : BundleGateInput) :
    wholeBundleProven g = true ↔
    g.numericalClassicalOk = true ∧
    g.numericalQuantumOk = true ∧
    g.obligations.recursionInQrom = true ∧
    g.obligations.threeLayerExtraction = true ∧
    g.obligations.plonky3RoundByRound = true ∧
    g.obligations.citedTheoremNumbers = true ∧
    g.obligations.poseidon2Cryptanalysis = true := by
  unfold wholeBundleProven allObligationsDischarged
  cases g with
  | mk nc nq ob =>
    cases ob with
    | mk r e p t c =>
      cases nc <;> cases nq <;> cases r <;> cases e <;> cases p <;> cases t <;> cases c <;> decide

theorem openObligationCount_zero_iff (o : BundleObligations) :
    openObligationCount o = 0 ↔ allObligationsDischarged o = true := by
  unfold openObligationCount allObligationsDischarged
  cases o with
  | mk r e p t c =>
    cases r <;> cases e <;> cases p <;> cases t <;> cases c <;> decide

theorem current_open_obligations_eq_five :
    openObligationCount currentObligations = OPEN_OBLIGATION_COUNT ∧
    OPEN_OBLIGATION_COUNT = 5 := by
  decide

theorem current_bundle_numerical_pass :
    currentBundleGate.numericalClassicalOk = true ∧
    currentBundleGate.numericalQuantumOk = true := by
  decide

/-- Today's whole-bundle proven gate stays `false` even though the modeled
    numerical sums pass, because all 5 proof obligations remain open. -/
theorem current_bundle_not_proven : wholeBundleProven currentBundleGate = false := by
  decide

/-- Any single open obligation forces `wholeBundleProven` to `false`,
    regardless of numerical margins. -/
theorem open_obligation_blocks_proven (g : BundleGateInput)
    (h : 0 < openObligationCount g.obligations) :
    wholeBundleProven g = false := by
  cases hval : wholeBundleProven g
  · rfl
  · have hall : allObligationsDischarged g.obligations = true := by
      have hiff := (wholeBundleProven_iff g).mp hval
      unfold allObligationsDischarged
      rw [hiff.2.2.1, hiff.2.2.2.1, hiff.2.2.2.2.1, hiff.2.2.2.2.2.1, hiff.2.2.2.2.2.2]
      rfl
    have hz := (openObligationCount_zero_iff g.obligations).mpr hall
    omega

end Bundle

#print axioms Bundle.keccak256_collision_bits_eq
#print axioms Bundle.keccak256_bundle_exceeds_target
#print axioms Bundle.keccak256_multi_proof_exceeds_target
#print axioms Bundle.poseidon2_sponge_partition
#print axioms Bundle.poseidon2_digest9_space_bounds
#print axioms Bundle.poseidon2_digest9_classical_collision
#print axioms Bundle.poseidon2_digest9_quantum_hash
#print axioms Bundle.poseidon2_digest8_below_124
#print axioms Bundle.poseidon2_digest9_headroom
#print axioms Bundle.union_shift_lower
#print axioms Bundle.union_shift_upper
#print axioms Bundle.max_bundle_proof_count
#print axioms Bundle.max_bundle_log_bounds
#print axioms Bundle.stage2_bundle_proof_count
#print axioms Bundle.stage2_bundle_log_bounds
#print axioms Bundle.max_bundle_capped_139_fails
#print axioms Bundle.max_bundle_numerical_classical_ok
#print axioms Bundle.max_bundle_numerical_quantum_ok
#print axioms Bundle.max_bundle_crate_quantum_fails
#print axioms Bundle.stage2_bundle_numerical_ok
#print axioms Bundle.wholeBundleProven_iff
#print axioms Bundle.openObligationCount_zero_iff
#print axioms Bundle.current_open_obligations_eq_five
#print axioms Bundle.current_bundle_numerical_pass
#print axioms Bundle.current_bundle_not_proven
#print axioms Bundle.open_obligation_blocks_proven

end Ghost.StarkMath
