/- STARK security-gate arithmetic in exact integer & power-of-two inequalities
   (zero floating point). Proves:
   1. Shipped standalone v2 configuration (blowup 2^4, 62 queries, ext-8,
      16+16 grinding counted at half, Keccak-256, 5-element salts) passes
      128-bit classical and 64-bit quantum proven gates, both in the zero-slack
      Johnson bound (132 classical / 70 quantum / 66 crate-quantum) and under
      exact BCIKS Theorem 8.3 finite-slack (m = 16).
   2. Historical v1 configuration (blowup 2^3, 43 queries) passes the old
      conjectured sanity floor (129 >= 128) yet mathematically fails the
      128/64 proven gate even with zero Johnson slack (72.5 classical / 40.25
      quantum).
   3. Half-grinding discipline: 61 queries with 10-bit grinding fails the
      128-bit proven gate under half-grinding (127 < 128) while passing if
      grinding were wrongly counted at full (132 >= 128).
   4. Scale-layer shapes (WIDE: 2^3, 96 queries; SHRINK: 2^5, 56 queries)
      meet >147/>77 and >145/>76 bits under exact BCIKS m = 16 arithmetic. -/
import StarkParams
import BabyBearField
import BabyBearExt8

namespace Ghost.StarkMath

namespace Security

/-- FRI shape parameters matching `FriShape` in proofs/src/stark.rs. -/
structure FriConfig where
  logBlowup : Nat
  numQueries : Nat
  queryPowBits : Nat
  batchPowBits : Nat
deriving DecidableEq, Repr

/-- Standalone parameter bundle matching `Parameters` + trace budget in proofs/src/stark.rs. -/
structure StandaloneParams where
  fri : FriConfig
  isKeccak256 : Bool
  merkleDigestBits : Nat
  transcriptDigestBits : Nat
  zeroKnowledge : Bool
  saltBits : Nat
  maxConstraintDegree : Nat
  traceHeight : Nat
  traceWidth : Nat
deriving DecidableEq, Repr

/-- Minimum trace height for zero-knowledge: `2 * (num_queries + D * points)`. -/
def zkMinTraceHeight (numQueries : Nat) : Nat :=
  2 * (numQueries + EXTENSION_DEGREE * TRACE_OPENING_POINTS)

/-- Early conjectured query sanity floor: `log_blowup * num_queries`. -/
def conjecturedQueryBits (f : FriConfig) : Nat :=
  f.logBlowup * f.numQueries

/-- Exact Johnson-regime classical query + half-grinding security in quarter-bits
    (1 bit = 4 quarter-bits): `2 * log_blowup * queries + 2 * query_pow_bits`,
    representing `(log_blowup * queries) / 2 + query_pow_bits / 2` bits exactly. -/
def classicalJohnsonQBits (f : FriConfig) : Nat :=
  2 * f.logBlowup * f.numQueries + 2 * f.queryPowBits

/-- Exact Johnson-regime quantum query + half-grinding security in quarter-bits
    under the design rule (base round-by-round bits halved, grinding at half once):
    `log_blowup * queries + 2 * query_pow_bits`, representing
    `(log_blowup * queries) / 4 + query_pow_bits / 2` bits exactly. -/
def quantumJohnsonQBits (f : FriConfig) : Nat :=
  f.logBlowup * f.numQueries + 2 * f.queryPowBits

/-- Conservative crate convention in `SecurityEstimate` (halving the entire
    classical figure including grinding): `(log_blowup * queries + query_pow_bits) / 4` bits. -/
def quantumCrateQBits (f : FriConfig) : Nat :=
  f.logBlowup * f.numQueries + f.queryPowBits

/-- Wrong full-grinding classical calculation in quarter-bits (for negative control):
    `(log_blowup * queries) / 2 + query_pow_bits` bits. -/
def classicalJohnsonFullGrindQBits (f : FriConfig) : Nat :=
  2 * f.logBlowup * f.numQueries + 4 * f.queryPowBits

/-- Exact power-of-two Johnson classical bound:
    `(sqrt(rho)^q * 2^(-g/2))^(-2) >= (2^target)^2`. -/
def johnsonClassicalPowOk (f : FriConfig) (targetBits : Nat) : Prop :=
  2 ^ (2 * targetBits) ≤ 2 ^ (f.logBlowup * f.numQueries + f.queryPowBits)

/-- Exact power-of-two Johnson quantum bound:
    `(sqrt(rho)^(q/2) * 2^(-g/2))^(-4) >= (2^target)^4`. -/
def johnsonQuantumPowOk (f : FriConfig) (targetBits : Nat) : Prop :=
  2 ^ (4 * targetBits) ≤ 2 ^ (f.logBlowup * f.numQueries + 2 * f.queryPowBits)

/-! ### Exact Fast Power Evaluation (Zero Threshold Hacks) -/

private def fastPowFuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then acc * base else acc
      fastPowFuel fuel (base * base) (exp / 2) acc'

def fastPow (b e : Nat) : Nat :=
  fastPowFuel (Nat.log2 e + 1) b e 1

private theorem lt_pow_succ_log2' (e : Nat) : e < 2 ^ (Nat.log2 e + 1) := by
  by_cases h0 : e = 0
  · subst h0; decide
  · exact (Nat.log2_lt h0).mp (Nat.lt_succ_self (Nat.log2 e))

private theorem fastPowFuel_spec :
    ∀ fuel base exp acc, exp < 2 ^ fuel →
      fastPowFuel fuel base exp acc = acc * base ^ exp
  | 0, _, exp, acc, hexp => by
    have h0 : exp = 0 := by simp only [Nat.pow_zero] at hexp; omega
    subst h0; simp [fastPowFuel]
  | fuel + 1, base, exp, acc, hexp => by
    simp only [fastPowFuel]
    split
    · next h0 => subst h0; simp
    · next hne =>
      have hdiv_lt : exp / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hexp; omega
      have hsq : (base * base) ^ (exp / 2) = base ^ (2 * (exp / 2)) := by
        rw [← Nat.pow_two, ← Nat.pow_mul]
      have hexp_eq : exp = 2 * (exp / 2) + exp % 2 := (Nat.div_add_mod exp 2).symm
      split
      · next hodd =>
        rw [fastPowFuel_spec fuel (base * base) (exp / 2) (acc * base) hdiv_lt, hsq]
        conv => rhs; rw [hexp_eq, hodd, Nat.pow_add, Nat.pow_one]
        rw [Nat.mul_assoc, Nat.mul_comm base]
      · next heven =>
        rw [fastPowFuel_spec fuel (base * base) (exp / 2) acc hdiv_lt, hsq]
        have hpow : 2 * (exp / 2) = exp := by omega
        rw [hpow]

theorem fastPow_spec (b e : Nat) : fastPow b e = b ^ e := by
  unfold fastPow
  rw [fastPowFuel_spec (Nat.log2 e + 1) b e 1 (lt_pow_succ_log2' e), Nat.one_mul]

/-- Exact BCIKS Theorem 8.3 classical query bound with Johnson list-decoding
    slack m = 16: `alpha = sqrt(rho) * (1 + 1/(2m)) = 2^(-b/2) * (33/32)`, so
    `alpha^q * 2^(-g/2) < 2^(-target)` iff
    `33^(2q) * 2^(2*target) < 2^((10 + b)*q + g)`. -/
def bciks16ClassicalOk (f : FriConfig) (targetBits : Nat) : Prop :=
  33 ^ (2 * f.numQueries) * 2 ^ (2 * targetBits) <
  2 ^ ((10 + f.logBlowup) * f.numQueries + f.queryPowBits)

/-- Exact BCIKS Theorem 8.3 quantum query bound with m = 16:
    `alpha^(q/2) * 2^(-g/2) < 2^(-target)` iff
    `33^(2q) * 2^(4*target) < 2^((10 + b)*q + 2*g)`. -/
def bciks16QuantumOk (f : FriConfig) (targetBits : Nat) : Prop :=
  33 ^ (2 * f.numQueries) * 2 ^ (4 * targetBits) <
  2 ^ ((10 + f.logBlowup) * f.numQueries + 2 * f.queryPowBits)

def bciks16ClassicalOkB (f : FriConfig) (targetBits : Nat) : Bool :=
  decide (fastPow 33 (2 * f.numQueries) * fastPow 2 (2 * targetBits) <
          fastPow 2 ((10 + f.logBlowup) * f.numQueries + f.queryPowBits))

def bciks16QuantumOkB (f : FriConfig) (targetBits : Nat) : Bool :=
  decide (fastPow 33 (2 * f.numQueries) * fastPow 2 (4 * targetBits) <
          fastPow 2 ((10 + f.logBlowup) * f.numQueries + 2 * f.queryPowBits))

theorem bciks16ClassicalOkB_iff (f : FriConfig) (targetBits : Nat) :
    bciks16ClassicalOkB f targetBits = true ↔ bciks16ClassicalOk f targetBits := by
  unfold bciks16ClassicalOkB bciks16ClassicalOk
  rw [fastPow_spec, fastPow_spec, fastPow_spec, decide_eq_true_eq]

theorem bciks16QuantumOkB_iff (f : FriConfig) (targetBits : Nat) :
    bciks16QuantumOkB f targetBits = true ↔ bciks16QuantumOk f targetBits := by
  unfold bciks16QuantumOkB bciks16QuantumOk
  rw [fastPow_spec, fastPow_spec, fastPow_spec, decide_eq_true_eq]

/-- Complete standalone parameter gate modeling spec 09 §4.1 and proofs/src/stark.rs. -/
def standaloneGateOk (p : StandaloneParams) : Bool :=
  decide (conjecturedQueryBits p.fri ≥ TARGET_CONJECTURED_BITS) &&
  decide (p.fri.queryPowBits ≤ MAX_GRINDING_BITS) &&
  decide (p.fri.batchPowBits ≤ MAX_GRINDING_BITS) &&
  decide (classicalJohnsonQBits p.fri ≥ 4 * TARGET_PROVEN_BITS) &&
  decide (quantumJohnsonQBits p.fri ≥ 4 * TARGET_QUANTUM_BITS) &&
  bciks16ClassicalOkB p.fri TARGET_PROVEN_BITS &&
  bciks16QuantumOkB p.fri TARGET_QUANTUM_BITS &&
  p.isKeccak256 &&
  decide (p.merkleDigestBits = DIGEST_BITS) &&
  decide (p.transcriptDigestBits = DIGEST_BITS) &&
  p.zeroKnowledge &&
  decide (p.saltBits ≥ MIN_SALT_BITS) &&
  decide (p.maxConstraintDegree ≤ 2 ^ p.fri.logBlowup) &&
  decide (p.maxConstraintDegree ≤ MAX_CONSTRAINT_DEGREE) &&
  decide (p.traceHeight ≤ MAX_TRACE_HEIGHT) &&
  decide (p.traceWidth ≤ MAX_TRACE_WIDTH) &&
  decide (zkMinTraceHeight p.fri.numQueries ≤ p.traceHeight)

/-! ### Extracted Concrete Configurations -/

def shippedStandaloneFri : FriConfig :=
  ⟨LOG_BLOWUP, NUM_QUERIES, QUERY_POW_BITS, BATCH_POW_BITS⟩

def shippedStandalone : StandaloneParams :=
  ⟨shippedStandaloneFri, true, DIGEST_BITS, DIGEST_BITS, true, SALT_BITS,
   MAX_CONSTRAINT_DEGREE, MAX_TRACE_HEIGHT, MAX_TRACE_WIDTH⟩

def historicalV1Fri : FriConfig :=
  ⟨HISTORICAL_LOG_BLOWUP, HISTORICAL_NUM_QUERIES, QUERY_POW_BITS, BATCH_POW_BITS⟩

def historicalV1 : StandaloneParams :=
  ⟨historicalV1Fri, true, DIGEST_BITS, DIGEST_BITS, true, SALT_BITS,
   MAX_CONSTRAINT_DEGREE, MAX_TRACE_HEIGHT, MAX_TRACE_WIDTH⟩

def shortGrindFri : FriConfig :=
  ⟨LOG_BLOWUP, SHORT_NUM_QUERIES, SHORT_QUERY_POW_BITS, BATCH_POW_BITS⟩

def shortGrindStandalone : StandaloneParams :=
  ⟨shortGrindFri, true, DIGEST_BITS, DIGEST_BITS, true, SALT_BITS,
   MAX_CONSTRAINT_DEGREE, MAX_TRACE_HEIGHT, MAX_TRACE_WIDTH⟩

def scaleWideFri : FriConfig :=
  ⟨SCALE_LOG_BLOWUP, SCALE_NUM_QUERIES, SCALE_QUERY_POW_BITS, SCALE_BATCH_POW_BITS⟩

def scaleShrinkFri : FriConfig :=
  ⟨SHRINK_LOG_BLOWUP, SHRINK_NUM_QUERIES, SCALE_QUERY_POW_BITS, SCALE_BATCH_POW_BITS⟩

/-! ### Standalone v2 Gate Theorems -/

theorem shipped_standalone_classical_bits :
    classicalJohnsonQBits shippedStandaloneFri = 4 * 132 ∧
    classicalJohnsonQBits shippedStandaloneFri ≥ 4 * TARGET_PROVEN_BITS := by
  decide

theorem shipped_standalone_quantum_bits :
    quantumJohnsonQBits shippedStandaloneFri = 4 * 70 ∧
    quantumJohnsonQBits shippedStandaloneFri ≥ 4 * TARGET_QUANTUM_BITS := by
  decide

theorem shipped_standalone_crate_quantum_bits :
    quantumCrateQBits shippedStandaloneFri = 4 * 66 ∧
    quantumCrateQBits shippedStandaloneFri ≥ 4 * TARGET_QUANTUM_BITS := by
  decide

theorem shipped_standalone_pow_bounds :
    johnsonClassicalPowOk shippedStandaloneFri TARGET_PROVEN_BITS ∧
    johnsonQuantumPowOk shippedStandaloneFri TARGET_QUANTUM_BITS := by
  constructor
  · exact Nat.pow_le_pow_right (by omega) (by decide)
  · exact Nat.pow_le_pow_right (by omega) (by decide)

theorem shipped_standalone_bciks16 :
    bciks16ClassicalOk shippedStandaloneFri TARGET_PROVEN_BITS ∧
    bciks16QuantumOk shippedStandaloneFri TARGET_QUANTUM_BITS :=
  ⟨(bciks16ClassicalOkB_iff _ _).mp (by decide),
   (bciks16QuantumOkB_iff _ _).mp (by decide)⟩

theorem shipped_standalone_passes_gate : standaloneGateOk shippedStandalone = true := by
  decide

theorem salt5_exceeds_128_bits :
    BABYBEAR_ORDER ^ SALT_ELEMS > 2 ^ SALT_BITS ∧
    2 ^ SALT_BITS > 2 ^ MIN_SALT_BITS := by
  decide

theorem zk_min_height_fits :
    zkMinTraceHeight NUM_QUERIES = 156 ∧
    zkMinTraceHeight NUM_QUERIES ≤ MAX_TRACE_HEIGHT := by
  decide

/-! ### Historical Disproved v1 Configuration Fails Proven 128/64 Gate -/

theorem historical_v1_passes_conjectured_floor :
    conjecturedQueryBits historicalV1Fri = 129 ∧
    conjecturedQueryBits historicalV1Fri ≥ TARGET_CONJECTURED_BITS := by
  decide

/-- 43 * 1.5 + 8 = 72.5 bits = 290 quarter-bits < 512 quarter-bits (128 bits). -/
theorem historical_v1_fails_proven_classical :
    classicalJohnsonQBits historicalV1Fri = 290 ∧
    classicalJohnsonQBits historicalV1Fri < 4 * TARGET_PROVEN_BITS := by
  decide

/-- 43 * 0.75 + 8 = 40.25 bits = 161 quarter-bits < 256 quarter-bits (64 bits). -/
theorem historical_v1_fails_proven_quantum :
    quantumJohnsonQBits historicalV1Fri = 161 ∧
    quantumJohnsonQBits historicalV1Fri < 4 * TARGET_QUANTUM_BITS := by
  decide

theorem historical_v1_fails_pow_bounds :
    ¬ johnsonClassicalPowOk historicalV1Fri TARGET_PROVEN_BITS ∧
    ¬ johnsonQuantumPowOk historicalV1Fri TARGET_QUANTUM_BITS := by
  constructor
  · intro h
    unfold johnsonClassicalPowOk at h
    have hlt : 2 ^ (historicalV1Fri.logBlowup * historicalV1Fri.numQueries +
        historicalV1Fri.queryPowBits) < 2 ^ (2 * TARGET_PROVEN_BITS) :=
      Nat.pow_lt_pow_right (by omega) (by decide)
    omega
  · intro h
    unfold johnsonQuantumPowOk at h
    have hlt : 2 ^ (historicalV1Fri.logBlowup * historicalV1Fri.numQueries +
        2 * historicalV1Fri.queryPowBits) < 2 ^ (4 * TARGET_QUANTUM_BITS) :=
      Nat.pow_lt_pow_right (by omega) (by decide)
    omega

theorem historical_v1_fails_gate : standaloneGateOk historicalV1 = false := by
  decide

/-! ### Grinding Discipline (Half vs. Full Grinding) -/

theorem half_grinding_strictly_weaker (f : FriConfig) (hg : 0 < f.queryPowBits) :
    classicalJohnsonQBits f < classicalJohnsonFullGrindQBits f := by
  unfold classicalJohnsonQBits classicalJohnsonFullGrindQBits
  omega

/-- Mirrors proofs/src/stark.rs `short` test (61 queries, 10-bit grinding):
    127 < 128 under half-grinding, 132 >= 128 if grinding is wrongly counted full. -/
theorem short_grinding_half_vs_full :
    classicalJohnsonQBits shortGrindFri = 4 * 127 ∧
    classicalJohnsonQBits shortGrindFri < 4 * TARGET_PROVEN_BITS ∧
    classicalJohnsonFullGrindQBits shortGrindFri = 4 * 132 ∧
    classicalJohnsonFullGrindQBits shortGrindFri ≥ 4 * TARGET_PROVEN_BITS ∧
    standaloneGateOk shortGrindStandalone = false := by
  decide

/-! ### Scale & Recursion Layer Per-Proof Bounds (BCIKS m = 16) -/

theorem scale_wide_johnson_and_bciks16 :
    classicalJohnsonQBits scaleWideFri = 4 * 152 ∧
    quantumJohnsonQBits scaleWideFri = 4 * 80 ∧
    bciks16ClassicalOk scaleWideFri 147 ∧
    bciks16QuantumOk scaleWideFri 77 :=
  ⟨by decide, by decide,
   (bciks16ClassicalOkB_iff _ _).mp (by decide),
   (bciks16QuantumOkB_iff _ _).mp (by decide)⟩

theorem scale_shrink_johnson_and_bciks16 :
    classicalJohnsonQBits scaleShrinkFri = 4 * 148 ∧
    quantumJohnsonQBits scaleShrinkFri = 4 * 78 ∧
    bciks16ClassicalOk scaleShrinkFri 145 ∧
    bciks16QuantumOk scaleShrinkFri 76 :=
  ⟨by decide, by decide,
   (bciks16ClassicalOkB_iff _ _).mp (by decide),
   (bciks16QuantumOkB_iff _ _).mp (by decide)⟩

/-- Gate soundness: passing `standaloneGateOk` entails both classical 128-bit
    and quantum 64-bit proven Johnson & BCIKS m=16 bounds, Keccak-256 256-bit
    digests, zero-knowledge mode, and >=128-bit salts. -/
theorem standaloneGateOk_sound (p : StandaloneParams) (h : standaloneGateOk p = true) :
    classicalJohnsonQBits p.fri ≥ 4 * TARGET_PROVEN_BITS ∧
    quantumJohnsonQBits p.fri ≥ 4 * TARGET_QUANTUM_BITS ∧
    bciks16ClassicalOk p.fri TARGET_PROVEN_BITS ∧
    bciks16QuantumOk p.fri TARGET_QUANTUM_BITS ∧
    p.isKeccak256 = true ∧
    p.zeroKnowledge = true ∧
    p.saltBits ≥ MIN_SALT_BITS := by
  unfold standaloneGateOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.1.1.1.1.2,
         (bciks16ClassicalOkB_iff _ _).mp h.1.1.1.1.1.1.1.1.1.1.1.2,
         (bciks16QuantumOkB_iff _ _).mp h.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.2,
         h.1.1.1.1.1.2⟩

end Security

#print axioms Security.shipped_standalone_classical_bits
#print axioms Security.shipped_standalone_quantum_bits
#print axioms Security.shipped_standalone_crate_quantum_bits
#print axioms Security.shipped_standalone_pow_bounds
#print axioms Security.shipped_standalone_bciks16
#print axioms Security.shipped_standalone_passes_gate
#print axioms Security.salt5_exceeds_128_bits
#print axioms Security.zk_min_height_fits
#print axioms Security.historical_v1_passes_conjectured_floor
#print axioms Security.historical_v1_fails_proven_classical
#print axioms Security.historical_v1_fails_proven_quantum
#print axioms Security.historical_v1_fails_pow_bounds
#print axioms Security.historical_v1_fails_gate
#print axioms Security.half_grinding_strictly_weaker
#print axioms Security.short_grinding_half_vs_full
#print axioms Security.scale_wide_johnson_and_bciks16
#print axioms Security.scale_shrink_johnson_and_bciks16
#print axioms Security.standaloneGateOk_sound

end Ghost.StarkMath
