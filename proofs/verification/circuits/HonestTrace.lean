/- C1 Honest Trace Completeness (`HonestTrace.lean`):
   Defines valid honest witness inputs independently of the AIR (purely in terms of
   mathematical Keccak-f[1600], sponge absorption, 96-bit natural-number conservation,
   non-zero switch condition, and 256-bit big-endian ordering), constructs the full-height
   trace (scheduled permutations + zero-input filler permutations + tail rows + constructive
   BabyBear inverse, conservation carries, and subtraction borrow witnesses), and proves
   `FullTraceSat` for all 7 exported Ghost statements. -/
import AllStatements

namespace Ghost.Circuits

-- =============================================================================
-- 1. Constructive BabyBear modular inverse via Bézout's identity
-- =============================================================================

theorem babybear_gcd_one {x : Nat} (hx0 : 0 < x) (hxm : x < modulus) : Nat.gcd x modulus = 1 := by
  have hd2 := Nat.gcd_dvd_right x modulus
  obtain ⟨k, hk⟩ := hd2
  have hprod : (Nat.gcd x modulus * k) % modulus = 0 := by rw [← hk, Nat.mod_self]
  rcases zeroProduct hprod with h1 | h2
  · have hle : Nat.gcd x modulus ≤ x := Nat.gcd_le_left modulus hx0
    have hpos : 0 < Nat.gcd x modulus := Nat.gcd_pos_of_pos_left modulus hx0
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    omega
  · have hgpos : 0 < Nat.gcd x modulus := Nat.gcd_pos_of_pos_left modulus hx0
    have hk_pos : 0 < k := by
      apply Nat.pos_of_mul_pos_left (a := Nat.gcd x modulus)
      rw [← hk]; unfold modulus; decide
    have hk_le : k ≤ modulus := by
      have h1 := Nat.le_mul_of_pos_left k hgpos
      omega
    have hkeq : k = modulus := by
      by_cases hlt : k < modulus
      · rw [Nat.mod_eq_of_lt hlt] at h2; omega
      · omega
    rw [hkeq] at hk
    have hm_eq : Nat.gcd x modulus * modulus = 1 * modulus := by omega
    exact Nat.eq_of_mul_eq_mul_right (by unfold modulus; decide) hm_eq

private theorem sumN_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i = g i) :
    sumN f n = sumN g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]

def egcd (a : Nat) : Nat → Int × Int
  | 0 => (1, 0)
  | b + 1 =>
    let uv := egcd (b + 1) (a % (b + 1))
    (uv.2, uv.1 - (a / (b + 1) : Nat) * uv.2)
termination_by b => b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos b)

theorem egcd_spec (a : Nat) : ∀ b : Nat,
    (a : Int) * (egcd a b).1 + (b : Int) * (egcd a b).2 = (Nat.gcd a b : Int)
  | 0 => by simp [egcd]
  | b + 1 => by
    have ih := egcd_spec (b + 1) (a % (b + 1))
    have hgcd : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) := by
      rw [Nat.gcd_comm a (b + 1), Nat.gcd_rec (b + 1) a, Nat.gcd_comm]
    rw [hgcd, ← ih]
    have hstep : egcd a (b + 1) =
        ((egcd (b + 1) (a % (b + 1))).2,
         (egcd (b + 1) (a % (b + 1))).1 - (a / (b + 1) : Nat) * (egcd (b + 1) (a % (b + 1))).2) := by
      rw [egcd]
    rw [hstep]
    dsimp only []
    have hdiv : (a : Int) = ((b + 1 : Nat) : Int) * (a / (b + 1) : Nat) + (a % (b + 1) : Nat) := by
      have := Nat.div_add_mod a (b + 1); omega
    rw [hdiv, Int.add_mul, Int.mul_sub, Int.mul_assoc]
    omega
termination_by b => b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos b)

def babybearInv (x : Nat) : Nat :=
  Int.toNat ((egcd x modulus).1 % (modulus : Int))

theorem babybearInv_lt (x : Nat) : babybearInv x < modulus := by
  unfold babybearInv
  have hm : (0 : Int) < (modulus : Int) := by unfold modulus; decide
  have h1 : 0 ≤ (egcd x modulus).1 % (modulus : Int) := Int.emod_nonneg _ (by omega)
  have h2 : (egcd x modulus).1 % (modulus : Int) < (modulus : Int) := Int.emod_lt_of_pos _ hm
  omega

theorem babybearInv_mul {x : Nat} (hx0 : 0 < x) (hxm : x < modulus) :
    fMul x (babybearInv x) = 1 := by
  have hbez := egcd_spec x modulus
  rw [babybear_gcd_one hx0 hxm] at hbez
  have hm_pos : (0 : Int) < (modulus : Int) := by unfold modulus; decide
  have hrem_nn : 0 ≤ (egcd x modulus).1 % (modulus : Int) := Int.emod_nonneg _ (by omega)
  have hcast : (babybearInv x : Int) = (egcd x modulus).1 % (modulus : Int) := by
    unfold babybearInv
    exact Int.toNat_of_nonneg hrem_nn
  have hmod_int : ((x : Int) * (babybearInv x : Int)) % (modulus : Int) = 1 := by
    rw [hcast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h1 : (x : Int) * (egcd x modulus).1 = 1 + (-(egcd x modulus).2) * (modulus : Int) := by
      rw [Int.neg_mul, Int.mul_comm (egcd x modulus).2 (modulus : Int)]; omega
    rw [h1, Int.add_mul_emod_self_right]
    unfold modulus; decide
  unfold fMul
  have hcast_eq : ((x * babybearInv x % modulus : Nat) : Int) = (1 : Int) := by
    rw [Int.natCast_emod, Int.natCast_mul]
    exact hmod_int
  exact Int.ofNat.inj hcast_eq

-- =============================================================================
-- 2. Constructive 96-bit conservation carry synthesis
-- =============================================================================

def consCarry (out rem fee : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => (amountLimb out j + amountLimb rem j + amountLimb fee j + consCarry out rem fee j) / 65536

theorem consCarry_le_two {out rem fee : Nat → Nat}
    (ho : validAmountWord out) (hr : validAmountWord rem) (hf : validAmountWord fee) :
    ∀ j ≤ 6, consCarry out rem fee j ≤ 2 := by
  intro j hj
  induction j with
  | zero => simp [consCarry]
  | succ j ih =>
    simp only [consCarry]
    have h1 := amountLimb_lt ho (j := j) (by omega)
    have h2 := amountLimb_lt hr (j := j) (by omega)
    have h3 := amountLimb_lt hf (j := j) (by omega)
    have h4 := ih (by omega)
    omega

theorem consCarry_exact {v out rem fee : Nat → Nat}
    (hv : validAmountWord v) (ho : validAmountWord out)
    (hr : validAmountWord rem) (hf : validAmountWord fee)
    (heq : amount96 v = amount96 out + amount96 rem + amount96 fee) :
    consCarry out rem fee 6 = 0 ∧
    ∀ j < 6,
      amountLimb out j + amountLimb rem j + amountLimb fee j + consCarry out rem fee j =
        amountLimb v j + 65536 * consCarry out rem fee (j + 1) := by
  -- Define digit `d j := (sum j) % 65536` and prove `sum of d` = `amount96 v`.
  let s : Nat → Nat := fun j => amountLimb out j + amountLimb rem j + amountLimb fee j + consCarry out rem fee j
  let d : Nat → Nat := fun j => s j % 65536
  have hstep : ∀ j < 6, s j = d j + 65536 * consCarry out rem fee (j + 1) := by
    intro j _
    dsimp only [s, d, consCarry]
    have := Nat.div_add_mod (amountLimb out j + amountLimb rem j + amountLimb fee j + consCarry out rem fee j) 65536
    omega
  have hd_lt : ∀ j < 6, d j < 65536 := fun j _ => Nat.mod_lt _ (by decide)
  have h0 := hstep 0 (by decide); have h1 := hstep 1 (by decide)
  have h2 := hstep 2 (by decide); have h3 := hstep 3 (by decide)
  have h4 := hstep 4 (by decide); have h5 := hstep 5 (by decide)
  have hc0 : consCarry out rem fee 0 = 0 := rfl
  have hv0 := amountLimb_lt hv (j := 0) (by decide)
  have hv1 := amountLimb_lt hv (j := 1) (by decide)
  have hv2 := amountLimb_lt hv (j := 2) (by decide)
  have hv3 := amountLimb_lt hv (j := 3) (by decide)
  have hv4 := amountLimb_lt hv (j := 4) (by decide)
  have hv5 := amountLimb_lt hv (j := 5) (by decide)
  have hd0 := hd_lt 0 (by decide); have hd1 := hd_lt 1 (by decide)
  have hd2 := hd_lt 2 (by decide); have hd3 := hd_lt 3 (by decide)
  have hd4 := hd_lt 4 (by decide); have hd5 := hd_lt 5 (by decide)
  rw [amount96_limbs hv, amount96_limbs ho, amount96_limbs hr, amount96_limbs hf] at heq
  dsimp only [s] at h0 h1 h2 h3 h4 h5
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5
  rw [hc0] at h0
  have htot :
      amountLimb v 0 + 65536 * (amountLimb v 1 + 65536 * (amountLimb v 2 +
        65536 * (amountLimb v 3 + 65536 * (amountLimb v 4 + 65536 * amountLimb v 5)))) =
      d 0 + 65536 * (d 1 + 65536 * (d 2 +
        65536 * (d 3 + 65536 * (d 4 + 65536 * (d 5 + 65536 * consCarry out rem fee 6))))) := by
    omega
  have hc6 : consCarry out rem fee 6 = 0 := by omega
  have heq0 : d 0 = amountLimb v 0 := by omega
  have heq1 : d 1 = amountLimb v 1 := by omega
  have heq2 : d 2 = amountLimb v 2 := by omega
  have heq3 : d 3 = amountLimb v 3 := by omega
  have heq4 : d 4 = amountLimb v 4 := by omega
  have heq5 : d 5 = amountLimb v 5 := by omega
  refine ⟨hc6, ?_⟩
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Nat.reduceAdd]; omega)

-- Encode a carry `c ∈ {0, 1, 2}` into 2 orthogonal bits `(c0, c1)` with `c0 + 2 * c1 = c` and `c0 * c1 = 0`.
def carryBit0 (c : Nat) : Nat := if c = 1 then 1 else 0
def carryBit1 (c : Nat) : Nat := if c = 2 then 1 else 0

theorem carryBits_valid {c : Nat} (hc : c ≤ 2) :
    isBit (carryBit0 c) ∧ isBit (carryBit1 c) ∧
    (carryBit0 c * carryBit1 c) % modulus = 0 ∧
    carryBit0 c + 2 * carryBit1 c = c := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · exact ⟨isBit_zero, isBit_zero, by decide, rfl⟩
  · exact ⟨isBit_one, isBit_zero, by decide, rfl⟩
  · exact ⟨isBit_zero, isBit_one, by decide, rfl⟩

-- =============================================================================
-- 3. KeccakAirSat invariance under non-Keccak column updates
-- =============================================================================

theorem keccakAirSat_of_agree {H : Nat} {t₁ t₂ : Trace}
    (h : KeccakAirSat H t₁)
    (hagree : ∀ r < H, ∀ c < numKeccakCols, t₁ r c = t₂ r c) :
    KeccakAirSat H t₂ := by
  have hsf : ∀ r < H, ∀ j < numRounds, stepFlag t₂ r j = stepFlag t₁ r j := fun r hr j hj =>
    (hagree r hr (stepFlagsBase + j) (by unfold stepFlagsBase numRounds numKeccakCols at *; omega)).symm
  have hex : ∀ r < H, exportFlag t₂ r = exportFlag t₁ r := fun r hr =>
    (hagree r hr exportCol (by unfold exportCol numKeccakCols; decide)).symm
  have hpre : ∀ r < H, ∀ i < 100, preLimb t₂ r i = preLimb t₁ r i := fun r hr i hi =>
    (hagree r hr (preimageBase + i) (by unfold preimageBase numKeccakCols; omega)).symm
  have ha : ∀ r < H, ∀ i < 100, aLimb t₂ r i = aLimb t₁ r i := fun r hr i hi =>
    (hagree r hr (aBase + i) (by unfold aBase numKeccakCols; omega)).symm
  have hc : ∀ r < H, ∀ x < 5, ∀ z < 64, cBit t₂ r x z = cBit t₁ r x z := fun r hr x hx z hz =>
    (hagree r hr (cBase + 64 * x + z) (by unfold cBase numKeccakCols; omega)).symm
  have hcp : ∀ r < H, ∀ x < 5, ∀ z < 64, cPrimeBit t₂ r x z = cPrimeBit t₁ r x z := fun r hr x hx z hz =>
    (hagree r hr (cPrimeBase + 64 * x + z) (by unfold cPrimeBase numKeccakCols; omega)).symm
  have hap : ∀ r < H, ∀ y < 5, ∀ x < 5, ∀ z < 64, aPrimeBit t₂ r y x z = aPrimeBit t₁ r y x z :=
    fun r hr y hy x hx z hz =>
      (hagree r hr (aPrimeBase + 64 * (5 * y + x) + z) (by unfold aPrimeBase numKeccakCols; omega)).symm
  have happ : ∀ r < H, ∀ i < 100, aPPLimb t₂ r i = aPPLimb t₁ r i := fun r hr i hi =>
    (hagree r hr (aPrimePrimeBase + i) (by unfold aPrimePrimeBase numKeccakCols; omega)).symm
  have happ00 : ∀ r < H, ∀ z < 64, aPP00Bit t₂ r z = aPP00Bit t₁ r z := fun r hr z hz =>
    (hagree r hr (aPrimePrime00BitsBase + z) (by unfold aPrimePrime00BitsBase numKeccakCols; omega)).symm
  have hout : ∀ r < H, ∀ i < 100, outLimb t₂ r i = outLimb t₁ r i := by
    intro r hr i hi
    unfold outLimb
    by_cases hi4 : i < 4
    · simp only [hi4, ↓reduceIte]
      exact (hagree r hr (aPrimePrimePrime00LimbsBase + i) (by unfold aPrimePrimePrime00LimbsBase numKeccakCols; omega)).symm
    · simp only [hi4, ↓reduceIte]; exact happ r hr i hi
  refine ⟨fun r hr c hc' => by rw [← hagree r hr c hc']; exact h.canonical r hr c hc',
          fun h0 => by rw [hsf 0 h0 0 (by decide)]; exact h.flagFirst0 h0,
          fun h0 j h1 hj => by rw [hsf 0 h0 j hj]; exact h.flagFirstRest h0 j h1 hj,
          fun r hr j hj => by rw [hsf (r + 1) hr ((j + 1) % numRounds) (Nat.mod_lt _ (by decide)), hsf r (by omega) j hj]; exact h.flagTrans r hr j hj,
          fun r hr => by rw [hex r hr]; exact h.exportBool r hr,
          fun r hr => by rw [hex r hr, hsf r hr 23 (by decide)]; exact h.exportNotFinal r hr,
          fun r hr i hi => by rw [hsf r hr 0 (by decide), ha r hr i hi, hpre r hr i hi]; exact h.firstStepPreimage r hr i hi,
          fun r hr i hi => by rw [hsf r (by omega) 23 (by decide), hpre (r + 1) hr i hi, hpre r (by omega) i hi]; exact h.transPreimage r hr i hi,
          fun r hr i hi => by rw [hsf r (by omega) 23 (by decide), ha (r + 1) hr i hi, hout r (by omega) i hi]; exact h.transNextA r hr i hi,
          fun r hr x hx z hz => by rw [hc r hr x hx z hz]; exact h.cBool r hr x hx z hz,
          fun r hr x hx z hz => by
            rw [hcp r hr x hx z hz, hc r hr x hx z hz,
                hc r hr ((x + 4) % 5) (Nat.mod_lt _ (by decide)) z hz,
                hc r hr ((x + 1) % 5) (Nat.mod_lt _ (by decide)) ((z + 63) % 64) (Nat.mod_lt _ (by decide))]
            exact h.cPrimeEq r hr x hx z hz,
          fun r hr y hy x hx z hz => by rw [hap r hr y hy x hx z hz]; exact h.aPrimeBool r hr y hy x hx z hz,
          fun r hr y hy x hx l hl => by
            have hidx : limbIdx y x l < 100 := by unfold limbIdx; omega
            rw [ha r hr (limbIdx y x l) hidx]
            have hp : packLimb (fun k => bitXor (aPrimeBit t₂ r y x (16 * l + k))
                (bitXor (cBit t₂ r x (16 * l + k)) (cPrimeBit t₂ r x (16 * l + k)))) =
                packLimb (fun k => bitXor (aPrimeBit t₁ r y x (16 * l + k))
                (bitXor (cBit t₁ r x (16 * l + k)) (cPrimeBit t₁ r x (16 * l + k)))) := by
              unfold packLimb
              apply packBits_congr
              intro k hk
              rw [hap r hr y hy x hx _ (by omega), hc r hr x hx _ (by omega), hcp r hr x hx _ (by omega)]
            rw [hp]; exact h.aRecompose r hr y hy x hx l hl,
          fun r hr x hx z hz => by
            rw [hap r hr 0 (by decide) x hx z hz, hap r hr 1 (by decide) x hx z hz,
                hap r hr 2 (by decide) x hx z hz, hap r hr 3 (by decide) x hx z hz,
                hap r hr 4 (by decide) x hx z hz, hcp r hr x hx z hz]
            exact h.thetaParity r hr x hx z hz,
          fun r hr y hy x hx l hl => by
            have hidx : limbIdx y x l < 100 := by unfold limbIdx; omega
            rw [happ r hr (limbIdx y x l) hidx]
            have hp : packLimb (fun k => chiBits (rhoPiBits (aPrimeBit t₂ r)) y x (16 * l + k)) =
                packLimb (fun k => chiBits (rhoPiBits (aPrimeBit t₁ r)) y x (16 * l + k)) := by
              unfold packLimb
              apply packBits_congr
              intro k hk
              unfold chiBits rhoPiBits
              dsimp only []
              rw [hap r hr ((x + 1) % 5) (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)),
                  hap r hr ((x + 2) % 5) (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)),
                  hap r hr x hx _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))]
            rw [hp]; exact h.chiRecompose r hr y hy x hx l hl,
          fun r hr z hz => by rw [happ00 r hr z hz]; exact h.aPP00Bool r hr z hz,
          fun r hr l hl => by
            have hidx : limbIdx 0 0 l < 100 := by unfold limbIdx; omega
            rw [happ r hr (limbIdx 0 0 l) hidx]
            have hp : packLimb (fun k => aPP00Bit t₂ r (16 * l + k)) =
                packLimb (fun k => aPP00Bit t₁ r (16 * l + k)) := by
              unfold packLimb; apply packBits_congr; intro k hk; exact happ00 r hr _ (by omega)
            rw [hp]; exact h.aPP00Recompose r hr l hl,
          fun r hr l hl => by
            rw [hout r hr l (by omega)]
            have hp : packLimb (fun k => bitXor (rcFlagSum t₂ r (16 * l + k)) (aPP00Bit t₂ r (16 * l + k))) =
                packLimb (fun k => bitXor (rcFlagSum t₁ r (16 * l + k)) (aPP00Bit t₁ r (16 * l + k))) := by
              unfold packLimb; apply packBits_congr; intro k hk
              have hrc : rcFlagSum t₂ r (16 * l + k) = rcFlagSum t₁ r (16 * l + k) := by
                unfold rcFlagSum
                apply sumN_congr
                intro j hj
                rw [hsf r hr j hj]
              rw [happ00 r hr _ (by omega), hrc]
            rw [hp]; exact h.iotaRecompose r hr l hl⟩

-- =============================================================================
-- 4. Independent Honest Witness Model & Constructive Full-Height Trace Builder
-- =============================================================================

-- Pure functional sponge execution over a statement schedule (no `Trace` or AIR!).
def honestPreState (spec : StatementSpec) (blocks : Nat → BlockBytes) : Nat → LimbState
  | 0 =>
    if 0 < spec.perms.length then absorbBlock zeroLimbState (blocks 0) else zeroLimbState
  | p + 1 =>
    if hp : p + 1 < spec.perms.length then
      if (spec.perms[p + 1]'hp).first then absorbBlock zeroLimbState (blocks (p + 1))
      else absorbBlock (keccakFLimbs (honestPreState spec blocks p)) (blocks (p + 1))
    else zeroLimbState

def honestOutState (spec : StatementSpec) (blocks : Nat → BlockBytes) (p : Nat) : LimbState :=
  keccakFLimbs (honestPreState spec blocks p)

theorem honestPreState_valid (spec : StatementSpec) (blocks : Nat → BlockBytes) (p : Nat) :
    validLimbState (honestPreState spec blocks p) := by
  cases p with
  | zero =>
    unfold honestPreState
    split
    · exact absorbBlock_valid zeroLimbState_valid _
    · exact zeroLimbState_valid
  | succ p =>
    unfold honestPreState
    split
    · split
      · exact absorbBlock_valid zeroLimbState_valid _
      · exact absorbBlock_valid (keccakFLimbs_valid _) _
    · exact zeroLimbState_valid

-- Structural well-formedness of an exported `StatementSpec` (verified by `decide` on all 7 specs!).
def specWellFormed (spec : StatementSpec) : Bool :=
  decide (0 < spec.geometry.height) &&
  decide (numRounds * spec.perms.length ≤ spec.geometry.height) &&
  (match spec.perms[0]? with | some p => p.first | none => true) &&
  (match spec.ordering with
   | none => true
   | some ord =>
     decide (ord.markerPerm + 1 < spec.perms.length) &&
     match spec.perms[ord.markerPerm + 1]? with
     | some nextPerm => nextPerm.first
     | none => false) &&
  (match spec.conservation with
   | none => true
   | some cons =>
     decide (cons.carries + 10 ≤ spec.geometry.carried) &&
     decide (cons.v + 6 ≤ spec.geometry.carried) &&
     decide (cons.remainder + 6 ≤ spec.geometry.carried) &&
     decide (cons.out + 32 ≤ spec.geometry.numPublic) &&
     decide (cons.fee + 32 ≤ spec.geometry.numPublic)) &&
  spec.perms.all (fun perm =>
    perm.limbTies.all (fun tie => decide (tie.hi < rateBytes) && decide (tie.lo < rateBytes)) &&
    (match perm.prevAt with | none => true | some a => decide (a + 32 ≤ rateBytes)) &&
    (match perm.nodeAt with | none => true | some a => decide (a + 64 ≤ rateBytes))) &&
  (match spec.switch with
   | none => true
   | some sw =>
     decide (sw.bit < spec.geometry.carried) &&
     decide (sw.nonzero + sw.nonzeroLen ≤ spec.geometry.carried) &&
     decide (sw.inverse < spec.geometry.carried) &&
     decide (255 * sw.nonzeroLen < modulus))

theorem all7_specs_wellFormed :
    specWellFormed coinRevealV1Spec = true ∧
    specWellFormed coinRevealV2Spec = true ∧
    specWellFormed dataRevealSpec = true ∧
    specWellFormed dataHoldSpec = true ∧
    specWellFormed policyRevealSpec = true ∧
    specWellFormed knowActionSpec = true ∧
    specWellFormed knowPreimageSpec = true := by
  decide

-- Independent mathematical validity of honest witness inputs (NO reference to `Trace` or AIR!).
structure HonestWitness (spec : StatementSpec) (pv : Nat → Nat) where
  carried : Nat → Nat
  blocks : Nat → BlockBytes
  dirs : Nat → Nat
  pvBytes : ∀ k < spec.geometry.numPublic, pv k < 256
  carriedCanon : ∀ c < spec.geometry.carried, carried c < modulus
  blocksValid : ∀ p < spec.perms.length, validBlockBytes (blocks p)
  dirsValid : ∀ p < spec.perms.length, dirs p = 0 ∨ dirs p = 1
  -- Byte sources & limb ties hold on the independent witness
  byteSources : ∀ (p : Nat) (hp : p < spec.perms.length) (i : Nat), i < rateBytes →
    match permSrcAt (spec.perms[p]'hp) i with
    | .const v => blocks p i = v
    | .pub k => blocks p i = pv k
    | .carried c => blocks p i % modulus = carried c % modulus
    | .gated c g => blocks p i % modulus = (carried g * carried c) % modulus
    | .free | .prev _ | .node _ => True
  limbTies : ∀ (p : Nat) (hp : p < spec.perms.length),
    ∀ tie ∈ (spec.perms[p]'hp).limbTies,
      (blocks p tie.hi * 256 + blocks p tie.lo) % modulus = carried tie.col % modulus
  -- Prev & Merkle node digest links match mathematical `honestOutState`
  prevLinks : ∀ (p : Nat) (hp : p < spec.perms.length) (atOff : Nat),
    (spec.perms[p]'hp).prevAt = some atOff →
    0 < p ∧ ∀ i < 32, blocks p (atOff + i) = squeezeDigest (honestOutState spec blocks (p - 1)) i
  nodeLinks : ∀ (p : Nat) (hp : p < spec.perms.length) (atOff : Nat),
    (spec.perms[p]'hp).nodeAt = some atOff →
    0 < p ∧
    (dirs p = 0 → ∀ i < 32, blocks p (atOff + i) = squeezeDigest (honestOutState spec blocks (p - 1)) i) ∧
    (dirs p = 1 → ∀ i < 32, blocks p (atOff + 32 + i) = squeezeDigest (honestOutState spec blocks (p - 1)) i)
  -- Public & carried outputs match mathematical `honestOutState`
  pubOutputs : ∀ (p : Nat) (hp : p < spec.perms.length) (dst : Nat),
    (spec.perms[p]'hp).output = some dst →
    ∀ i < 32, pv (dst + i) = squeezeDigest (honestOutState spec blocks p) i
  carriedOutputs : ∀ (p : Nat) (hp : p < spec.perms.length) (co : CarriedOutSpec),
    (spec.perms[p]'hp).carriedOutput = some co →
    (match co.gate with | none => True | some g => carried g = 0 ∨ carried g = 1) ∧
    ((match co.gate with | none => True | some g => carried g = 1) →
      ∀ i < 32, carried (co.col + i) = squeezeDigest (honestOutState spec blocks p) i)
  pubConsts : ∀ kv ∈ spec.publicConsts, pv kv.1 = kv.2
  zeroCarried : ∀ c ∈ spec.zeroCarried, carried c = 0
  -- Independent mathematical conservation in `Nat` (carried carry bits match constructive `consCarry`)
  conservation : ∀ cons, spec.conservation = some cons →
    ∃ vWord remWord : Nat → Nat,
      validAmountWord vWord ∧ validAmountWord remWord ∧
      (∀ i < 20, pv (cons.out + i) = 0) ∧ (∀ i < 20, pv (cons.fee + i) = 0) ∧
      (∀ j < 6, carried (cons.v + j) = amountLimb vWord j) ∧
      (∀ j < 6, carried (cons.remainder + j) = amountLimb remWord j) ∧
      amount96 vWord = amount96 (fun i => pv (cons.out + i)) + amount96 remWord + amount96 (fun i => pv (cons.fee + i)) ∧
      (∀ j, 1 ≤ j → j < 6 →
        carried (cons.carries + 2 * (j - 1)) = carryBit0 (consCarry (fun i => pv (cons.out + i)) remWord (fun i => pv (cons.fee + i)) j) ∧
        carried (cons.carries + 2 * (j - 1) + 1) = carryBit1 (consCarry (fun i => pv (cons.out + i)) remWord (fun i => pv (cons.fee + i)) j))
  -- Independent mathematical switch non-zero condition (carried inverse matches constructive `babybearInv`)
  switch : ∀ sw, spec.switch = some sw →
    (carried sw.bit = 0 ∨ carried sw.bit = 1) ∧
    (∀ k < sw.nonzeroLen, carried (sw.nonzero + k) < 256) ∧
    (carried sw.bit = 1 →
      (∃ k < sw.nonzeroLen, carried (sw.nonzero + k) ≠ 0) ∧
      carried sw.inverse = babybearInv (sumN (fun k => carried (sw.nonzero + k)) sw.nonzeroLen))
  -- Independent mathematical DataHold strict gap ordering in `Nat` (borrow/diff bits are synthesized automatically!)
  ordering : ∀ ord, spec.ordering = some ord →
    let marker := squeezeDigest (honestOutState spec blocks ord.markerPerm)
    let low := fun i => blocks (ord.markerPerm + 1) (ord.valueAt + i)
    let next := fun i => blocks (ord.markerPerm + 1) (ord.nextAt + i)
    ord.valueAt + 32 ≤ rateBytes ∧ ord.nextAt + 32 ≤ rateBytes ∧
    readBE low 32 < readBE marker 32 ∧
    (readBE marker 32 < readBE next 32 ∨ ∀ i < 32, next i = 0)

-- Ordering witness bit helper on `lastRow ord.markerPerm` (purely constructive from `low, marker, next`).
def orderingWitnessBit (low marker next : Nat → Nat) (z : Nat) : Nat :=
  let zeroN : Nat := if sumN next 32 = 0 then 1 else 0
  if z < 256 then
    (marker (z / 8) / 2 ^ (z % 8)) % 2
  else if z < 512 then
    (subDiffVec low marker ((z - 256) / 8) / 2 ^ ((z - 256) % 8)) % 2
  else if z < 544 then
    subBorrowVec low marker (z - 512)
  else if z < 800 then
    (subDiffVec marker next ((z - 544) / 8) / 2 ^ ((z - 544) % 8)) % 2
  else if z < 832 then
    subBorrowVec marker next (z - 800)
  else if z = 832 then
    zeroN
  else 0

private theorem orderingWitnessBit_le_one (low marker next : Nat → Nat) (z : Nat) :
    orderingWitnessBit low marker next z ≤ 1 := by
  unfold orderingWitnessBit
  dsimp only []
  by_cases c1 : z < 256
  · simp only [c1, ↓reduceIte]; omega
  by_cases c2 : z < 512
  · simp only [c1, c2, ↓reduceIte]; omega
  by_cases c3 : z < 544
  · simp only [c1, c2, c3, ↓reduceIte]; exact subBorrowVec_le_one low marker (z - 512)
  by_cases c4 : z < 800
  · simp only [c1, c2, c3, c4, ↓reduceIte]; omega
  by_cases c5 : z < 832
  · simp only [c1, c2, c3, c4, c5, ↓reduceIte]; exact subBorrowVec_le_one marker next (z - 800)
  by_cases c6 : z = 832
  · subst c6
    simp only [show ¬(832 < 256) by decide, show ¬(832 < 512) by decide,
               show ¬(832 < 544) by decide, show ¬(832 < 800) by decide,
               show ¬(832 < 832) by decide, ↓reduceIte]
    split <;> omega
  · simp only [c1, c2, c3, c4, c5, c6, ↓reduceIte]; omega

-- Constructive full-height trace builder across ALL `H` rows (scheduled + filler + tail).
def buildHonestTrace (spec : StatementSpec) (pv : Nat → Nat) (w : HonestWitness spec pv) : Trace :=
  fun r col =>
    if col < numKeccakCols then
      honestKeccakCol (honestPreState spec w.blocks) r col
    else if col < dirCol then
      let z := col - bitsBase
      let p := r / numRounds
      let m := r % numRounds
      if m = 0 then
        if p < spec.perms.length then
          (w.blocks p (z / 8) / 2 ^ (z % 8)) % 2
        else 0
      else if m = 23 then
        match spec.ordering with
        | some ord =>
          if p = ord.markerPerm then
            let marker := squeezeDigest (honestOutState spec w.blocks ord.markerPerm)
            let low := fun i => w.blocks (ord.markerPerm + 1) (ord.valueAt + i)
            let next := fun i => w.blocks (ord.markerPerm + 1) (ord.nextAt + i)
            orderingWitnessBit low marker next z
          else if hp1 : p + 1 < spec.perms.length then
            if !(spec.perms[p + 1]'hp1).first then
              (honestOutState spec w.blocks p (z / 16) / 2 ^ (z % 16)) % 2
            else 0
          else 0
        | none =>
          if hp1 : p + 1 < spec.perms.length then
            if !(spec.perms[p + 1]'hp1).first then
              (honestOutState spec w.blocks p (z / 16) / 2 ^ (z % 16)) % 2
            else 0
          else 0
      else 0
    else if col = dirCol then
      let p := r / numRounds
      let m := r % numRounds
      if m = 0 ∧ p < spec.perms.length then w.dirs p else 0
    else
      w.carried (col - carryBase)

-- Helper: `packByte` over bit extraction recovers any byte `< 256`.
private theorem packByte_extract {b : Nat} (hb : b < 256) :
    packByte (fun z => (b / 2 ^ z) % 2) = b :=
  packBits_extract_bit (n := 8) hb

-- Helper: `blockByte` on `firstRow p` of `buildHonestTrace` recovers `w.blocks p i`!
theorem honestTrace_blockByte {spec : StatementSpec} {pv : Nat → Nat} (w : HonestWitness spec pv)
    {p i : Nat} (hp : p < spec.perms.length) (hi : i < rateBytes) :
    blockByte (buildHonestTrace spec pv w) (firstRow p) i = w.blocks p i := by
  unfold blockByte packByte
  have hbits : ∀ z < 8, blockBit (buildHonestTrace spec pv w) (firstRow p) (8 * i + z) =
      (w.blocks p i / 2 ^ z) % 2 := by
    intro z hz
    unfold blockBit buildHonestTrace firstRow
    have hlt1 : ¬(bitsBase + (8 * i + z) < numKeccakCols) := by unfold bitsBase numKeccakCols; omega
    have hlt2 : bitsBase + (8 * i + z) < dirCol := by unfold bitsBase dirCol rateBytes at *; omega
    have hsub : bitsBase + (8 * i + z) - bitsBase = 8 * i + z := by omega
    have hdiv_r : numRounds * p / numRounds = p := Nat.mul_div_right p (by decide)
    have hmod_r : numRounds * p % numRounds = 0 := Nat.mul_mod_right numRounds p
    have hdiv8 : (8 * i + z) / 8 = i := by
      rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hz, Nat.add_zero]
    have hmod8 : (8 * i + z) % 8 = z := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
    simp only [hlt1, hlt2, ↓reduceIte, hsub, hdiv_r, hmod_r, hp, hdiv8, hmod8]
  rw [packBits_congr hbits]
  exact packByte_extract (w.blocksValid p hp i hi)

-- Helper: `preLimb` on `firstRow p` of `buildHonestTrace` recovers `honestPreState spec w.blocks p j`.
theorem honestTrace_preLimb {spec : StatementSpec} {pv : Nat → Nat} (w : HonestWitness spec pv)
    {p j : Nat} (hj : j < 100) :
    preLimb (buildHonestTrace spec pv w) (firstRow p) j = honestPreState spec w.blocks p j := by
  unfold preLimb buildHonestTrace firstRow
  have hlt : preimageBase + j < numKeccakCols := by unfold preimageBase numKeccakCols; omega
  simp only [hlt, ↓reduceIte]
  unfold honestKeccakCol numRounds exportCol preimageBase aBase
  have hdiv : 24 * p / 24 = p := Nat.mul_div_right p (by decide)
  simp only [show ¬(25 + j < 24) by omega, show ¬(25 + j = 24) by omega,
             show 25 + j < 125 by omega, ↓reduceIte, show 25 + j - 25 = j by omega, hdiv]

-- Helper: `outLimb` on `lastRow p` of `buildHonestTrace` recovers `honestOutState spec w.blocks p j`.
theorem honestTrace_outLimb {spec : StatementSpec} {pv : Nat → Nat} (w : HonestWitness spec pv)
    {p j : Nat} (hfit : numRounds * (p + 1) ≤ spec.geometry.height) (hj : j < 100) :
    outLimb (buildHonestTrace spec pv w) (lastRow p) j = honestOutState spec w.blocks p j := by
  have hk_raw : KeccakAirSat spec.geometry.height (honestKeccakCol (honestPreState spec w.blocks)) :=
    honestKeccak_sat (honestPreState_valid spec w.blocks)
  have hk := keccakAirSat_of_agree hk_raw (t₂ := buildHonestTrace spec pv w)
    (fun r _ c hc => by unfold buildHonestTrace; simp [hc])
  have hblk := (keccakBlock_sound hk hfit).2.2 j hj
  rw [show lastRow p = numRounds * p + 23 from rfl, hblk]
  exact keccakFLimbs_congr (fun i hi => honestTrace_preLimb w hi) j hj

-- =============================================================================
-- 5. Master C1 Honest Trace Completeness Theorem
-- =============================================================================

theorem honestTrace_C1_complete {spec : StatementSpec} {pv : Nat → Nat}
    (hwf : specWellFormed spec = true)
    (w : HonestWitness spec pv) :
    let t := buildHonestTrace spec pv w
    FullTraceSat spec t pv ∧
    (∀ p < spec.perms.length, ∀ i < 100, outLimb t (lastRow p) i = honestOutState spec w.blocks p i) ∧
    (∀ p < spec.perms.length, ∀ i < rateBytes, blockByte t (firstRow p) i = w.blocks p i) ∧
    (∀ p < spec.perms.length, dirBit t (firstRow p) = w.dirs p) ∧
    (∀ r < spec.geometry.height, ∀ c < spec.geometry.carried, t r (carryBase + c) = w.carried c) := by
  -- Extract well-formedness facts from `hwf`.
  unfold specWellFormed at hwf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨⟨⟨⟨⟨⟨hH_pos, hPerms_fit⟩, hFirst0⟩, hOrdWf⟩, hConsWf⟩, hPermsWf⟩, hSwWf⟩ := hwf
  have hPermBounds : ∀ (p : Nat) (hp : p < spec.perms.length),
      (∀ tie ∈ (spec.perms[p]'hp).limbTies, tie.hi < rateBytes ∧ tie.lo < rateBytes) ∧
      (∀ atOff, (spec.perms[p]'hp).prevAt = some atOff → atOff + 32 ≤ rateBytes) ∧
      (∀ atOff, (spec.perms[p]'hp).nodeAt = some atOff → atOff + 64 ≤ rateBytes) := by
    intro p hp
    rw [List.all_eq_true] at hPermsWf
    have hp_ok := hPermsWf (spec.perms[p]'hp) (List.getElem_mem hp)
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp_ok
    refine ⟨fun tie htie => hp_ok.1.1 tie htie, ?_, ?_⟩
    · intro atOff hprev; have := hp_ok.1.2; rw [hprev] at this; simpa using this
    · intro atOff hnode; have := hp_ok.2; rw [hnode] at this; simpa using this
  let t := buildHonestTrace spec pv w
  -- Helper: `t r (carryBase + c) = w.carried c` for every `r, c`.
  have hcarry : ∀ r c, t r (carryBase + c) = w.carried c := by
    intro r c
    unfold t buildHonestTrace
    have h1 : ¬(carryBase + c < numKeccakCols) := by unfold carryBase numKeccakCols; omega
    have h2 : ¬(carryBase + c < dirCol) := by unfold carryBase dirCol; omega
    have h3 : ¬(carryBase + c = dirCol) := by unfold carryBase dirCol; omega
    simp only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]
  -- Helper: `dirBit t (firstRow p) = w.dirs p` for `p < spec.perms.length`.
  have hdir : ∀ p < spec.perms.length, dirBit t (firstRow p) = w.dirs p := by
    intro p hp
    unfold dirBit t buildHonestTrace firstRow
    have h1 : ¬(dirCol < numKeccakCols) := by unfold dirCol numKeccakCols; decide
    have h2 : ¬(dirCol < dirCol) := Nat.lt_irrefl _
    have hdiv : numRounds * p / numRounds = p := Nat.mul_div_right p (by decide)
    have hmod : numRounds * p % numRounds = 0 := Nat.mul_mod_right numRounds p
    simp only [h1, h2, ↓reduceIte, hdiv, hmod, hp, and_self]
  -- Helper: `KeccakAirSat`.
  have hKeccak : KeccakAirSat spec.geometry.height t :=
    keccakAirSat_of_agree
      (honestKeccak_sat (H := spec.geometry.height) (honestPreState_valid spec w.blocks))
      (fun r _ c hc => by unfold t buildHonestTrace; simp [hc])
  -- Helper: every `blockBit t r z ≤ 1` and `dirBit t r ≤ 1`.
  have hbit_le1 : ∀ r z, z < numBits → blockBit t r z = 0 ∨ blockBit t r z = 1 := by
    intro r z hz
    suffices hle : blockBit t r z ≤ 1 by omega
    unfold blockBit t buildHonestTrace
    have h1 : ¬(bitsBase + z < numKeccakCols) := by unfold bitsBase numKeccakCols; omega
    have h2 : bitsBase + z < dirCol := by unfold bitsBase dirCol numBits at *; omega
    simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
    by_cases hm0 : r % numRounds = 0
    · simp only [hm0, ↓reduceIte]; split <;> omega
    · simp only [hm0, ↓reduceIte]
      by_cases hm23 : r % numRounds = 23
      · simp only [hm23, ↓reduceIte]
        cases spec.ordering with
        | none =>
          dsimp only []
          split
          · split <;> omega
          · omega
        | some ord =>
          dsimp only []
          by_cases hmp : r / numRounds = ord.markerPerm
          · simp only [hmp, ↓reduceIte]; exact orderingWitnessBit_le_one _ _ _ z
          · simp only [hmp, ↓reduceIte]
            split
            · split <;> omega
            · omega
      · simp only [hm23, ↓reduceIte]; omega
  have hdir_le1 : ∀ r, dirBit t r = 0 ∨ dirBit t r = 1 := by
    intro r
    unfold dirBit t buildHonestTrace
    have h1 : ¬(dirCol < numKeccakCols) := by unfold dirCol numKeccakCols; decide
    have h2 : ¬(dirCol < dirCol) := Nat.lt_irrefl _
    simp only [h1, h2, ↓reduceIte]
    by_cases hcond : r % numRounds = 0 ∧ r / numRounds < spec.perms.length
    · rw [if_pos hcond]; exact w.dirsValid _ hcond.2
    · rw [if_neg hcond]; exact Or.inl rfl
  have hBitsDir : BitsDirSat spec.geometry.height t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r _ z hz; rcases hbit_le1 r z hz with h | h <;> (rw [h]; unfold modulus; decide)
    · intro r _; rcases hdir_le1 r with h | h <;> (rw [h]; unfold modulus; decide)
    · intro r _ z hz; rcases hbit_le1 r z hz with h0 | h1; rw [h0]; exact isBit_zero; rw [h1]; exact isBit_one
    · intro r _; rcases hdir_le1 r with h0 | h1; rw [h0]; exact isBit_zero; rw [h1]; exact isBit_one
  -- Helper: `blockBit t (lastRow (p - 1)) z` for a continuation block `p`.
  have hcont_bit : ∀ (p : Nat) (hp : p < spec.perms.length),
      (spec.perms[p]'hp).first = false →
      0 < p ∧ ∀ z < numBits,
        blockBit t (lastRow (p - 1)) z = (honestOutState spec w.blocks (p - 1) (z / 16) / 2 ^ (z % 16)) % 2 := by
    intro p hp hfalse
    have hp_pos : 0 < p := by
      cases p with
      | zero =>
        rw [List.getElem?_eq_getElem hp] at hFirst0
        dsimp only [] at hFirst0
        rw [hfalse] at hFirst0; exact absurd hFirst0 (by decide)
      | succ _ => omega
    refine ⟨hp_pos, ?_⟩
    intro z hz
    unfold blockBit t buildHonestTrace lastRow
    have h1 : ¬(bitsBase + z < numKeccakCols) := by unfold bitsBase numKeccakCols; omega
    have h2 : bitsBase + z < dirCol := by unfold bitsBase dirCol numBits at *; omega
    have hdiv : (numRounds * (p - 1) + 23) / numRounds = p - 1 := by
      unfold numRounds; omega
    have hmod : (numRounds * (p - 1) + 23) % numRounds = 23 := by
      unfold numRounds; omega
    have hp1 : p - 1 + 1 = p := by omega
    have hp1_lt : p - 1 + 1 < spec.perms.length := by omega
    have hnot_first : (!(spec.perms[p - 1 + 1]'hp1_lt).first) = true := by
      simp only [hp1, hfalse]; rfl
    simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left, hdiv, hmod, show (23 : Nat) ≠ 0 by decide]
    cases hord : spec.ordering with
    | none =>
      simp only [hp1_lt, ↓reduceDIte, hnot_first, ↓reduceIte]
    | some ord =>
      rw [hord] at hOrdWf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOrdWf
      have hne_ord : ¬(p - 1 = ord.markerPerm) := by
        intro heq
        have hlt_ord : ord.markerPerm + 1 < spec.perms.length := hOrdWf.1
        have hmf := hOrdWf.2
        rw [List.getElem?_eq_getElem hlt_ord] at hmf
        have heq_p : ord.markerPerm + 1 = p := by omega
        simp only [heq_p, hfalse] at hmf
        exact absurd hmf (by decide)
      simp only [hne_ord, ↓reduceIte, hp1_lt, ↓reduceDIte, hnot_first]
  -- Assemble `FullTraceSat spec t pv`!
  have hSat : FullTraceSat spec t pv := by
    refine ⟨w.pvBytes,
            fun r _ c hc => by rw [hcarry r c]; exact w.carriedCanon c hc,
            hKeccak, hBitsDir, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, w.pubConsts, ?_, ?_, ?_, ?_⟩
    -- 1. `firstOrCont`
    · intro p hp
      by_cases hfp : (spec.perms[p]'hp).first = true
      · simp only [hfp, ↓reduceIte]
        have hpre_eq : ∀ j < 100, preLimb t (numRounds * p) j =
            absorbBlock zeroLimbState (w.blocks p) j := by
          intro j hj
          rw [show numRounds * p = firstRow p from rfl, honestTrace_preLimb w hj]
          cases p with
          | zero => simp [honestPreState, hp]
          | succ p' => simp [honestPreState, hp, hfp]
        refine ⟨?_, ?_⟩
        · intro j hj
          rw [hpre_eq j (by unfold rateLimbs at hj; omega),
              absorbBlock_zero (w.blocksValid p hp) j (by unfold rateLimbs at hj; omega),
              if_pos hj]
          unfold blockLimb
          rw [show numRounds * p = firstRow p from rfl,
              honestTrace_blockByte w hp (by unfold rateLimbs rateBytes at *; omega),
              honestTrace_blockByte w hp (by unfold rateLimbs rateBytes at *; omega)]
        · intro j hj1 hj2
          rw [hpre_eq j (by unfold stateLimbs at hj2; omega),
              absorbBlock_zero (w.blocksValid p hp) j (by unfold stateLimbs at hj2; omega),
              if_neg (by omega)]
          rfl
      · have hfalse : (spec.perms[p]'hp).first = false := by
          cases hb : (spec.perms[p]'hp).first <;> simp_all
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hp_pos, hcbits⟩ := hcont_bit p hp hfalse
        have hfit_prev : numRounds * (p - 1 + 1) ≤ spec.geometry.height := by unfold numRounds at *; omega
        have hout_prev : ∀ j < 100, outLimb t (numRounds * (p - 1) + 23) j = honestOutState spec w.blocks (p - 1) j :=
          fun j hj => honestTrace_outLimb w hfit_prev hj
        have hpre_eq : ∀ j < 100, preLimb t (numRounds * p) j =
            absorbBlock (honestOutState spec w.blocks (p - 1)) (w.blocks p) j := by
          intro j hj
          rw [show numRounds * p = firstRow p from rfl, honestTrace_preLimb w hj]
          cases p with
          | zero => omega
          | succ p' =>
            simp only [honestPreState, hp, ↓reduceDIte, hfalse, Bool.false_eq_true, ↓reduceIte,
                       Nat.add_sub_cancel, honestOutState]
        refine ⟨hp_pos, ?_, ?_, ?_⟩
        · intro j hj
          rw [hout_prev j (by unfold rateLimbs at hj; omega), blockLimb_eq_packLimb]
          have hpack : packLimb (fun z => blockBit t (numRounds * (p - 1) + 23) (16 * j + z)) =
              honestOutState spec w.blocks (p - 1) j := by
            unfold packLimb
            rw [show packBits (fun z => blockBit t (numRounds * (p - 1) + 23) (16 * j + z)) 16 =
                packBits (fun z => (honestOutState spec w.blocks (p - 1) j / 2 ^ z) % 2) 16 from
              packBits_congr (fun z hz => by
                have hc := hcbits (16 * j + z) (by unfold rateLimbs numBits at *; omega)
                rw [show (16 * j + z) / 16 = j by omega, show (16 * j + z) % 16 = z by omega] at hc
                exact hc)]
            exact packBits_extract_bit (keccakFLimbs_valid _ j (by unfold rateLimbs at hj; omega))
          rw [hpack]
        · intro j hj
          rw [hpre_eq j (by unfold rateLimbs at hj; omega)]
          unfold absorbBlock
          simp only [hj, ↓reduceIte]
          unfold xorLimb packLimb
          apply congrArg (· % modulus)
          apply packBits_congr
          intro z hz
          have hc1 := hcbits (16 * j + z) (by unfold rateLimbs numBits at *; omega)
          rw [show (16 * j + z) / 16 = j by omega, show (16 * j + z) % 16 = z by omega] at hc1
          rw [show numRounds * (p - 1) + 23 = lastRow (p - 1) from rfl, hc1]
          have hcur_bit : blockBit t (numRounds * p) (16 * j + z) =
              (pairLE (w.blocks p (2 * j)) (w.blocks p (2 * j + 1)) / 2 ^ z) % 2 := by
            have hbl : blockLimb t (numRounds * p) j = pairLE (w.blocks p (2 * j)) (w.blocks p (2 * j + 1)) := by
              unfold blockLimb
              rw [show numRounds * p = firstRow p from rfl,
                  honestTrace_blockByte w hp (by unfold rateLimbs rateBytes at *; omega),
                  honestTrace_blockByte w hp (by unfold rateLimbs rateBytes at *; omega)]
            rw [← hbl, blockLimb_eq_packLimb]
            exact (packBits_bit (fun k hk => blockBit_le_one hBitsDir (by unfold numRounds at *; omega)
              (by unfold rateLimbs numBits at *; omega)) hz).symm
          rw [hcur_bit]
        · intro j hj1 hj2
          rw [hpre_eq j (by unfold stateLimbs at hj2; omega), hout_prev j (by unfold stateLimbs at hj2; omega)]
          unfold absorbBlock
          simp only [show ¬(j < rateLimbs) by omega, ↓reduceIte]
    -- 2. `byteSources`
    · intro p hp i hi
      have hsrc := w.byteSources p hp i hi
      rw [honestTrace_blockByte w hp hi]
      cases hsrc_eq : permSrcAt (spec.perms[p]'hp) i with
      | const v => rw [hsrc_eq] at hsrc; exact hsrc
      | pub k => rw [hsrc_eq] at hsrc; exact hsrc
      | carried c => rw [hsrc_eq] at hsrc; dsimp only [] at hsrc ⊢; rw [hcarry]; exact hsrc
      | gated c g => rw [hsrc_eq] at hsrc; dsimp only [] at hsrc ⊢; rw [hcarry, hcarry]; exact hsrc
      | free | prev _ | node _ => trivial
    -- 3. `limbTies`
    · intro p hp tie hmem
      have ht := w.limbTies p hp tie hmem
      obtain ⟨hhi, hlo⟩ := (hPermBounds p hp).1 tie hmem
      rw [honestTrace_blockByte w hp hhi, honestTrace_blockByte w hp hlo, hcarry]
      exact ht
    -- 4. `prevLinks`
    · intro p hp atOff hprev
      obtain ⟨hp_pos, hlink⟩ := w.prevLinks p hp atOff hprev
      have hat := (hPermBounds p hp).2.1 atOff hprev
      refine ⟨hp_pos, ?_⟩
      intro j hj
      have hfit_prev : numRounds * (p - 1 + 1) ≤ spec.geometry.height := by unfold numRounds at *; omega
      rw [honestTrace_outLimb w hfit_prev (by unfold digestLimbs at hj; omega)]
      have h1 : atOff + 2 * j < rateBytes := by unfold digestLimbs at hj; omega
      have h2 : atOff + 2 * j + 1 < rateBytes := by unfold digestLimbs at hj; omega
      rw [honestTrace_blockByte w hp h1, honestTrace_blockByte w hp h2,
          show atOff + 2 * j + 1 = atOff + (2 * j + 1) by omega,
          hlink (2 * j) (by unfold digestLimbs at hj; omega),
          hlink (2 * j + 1) (by unfold digestLimbs at hj; omega)]
      dsimp only [honestOutState]
      rw [pairLE_squeezeDigest (keccakFLimbs_valid _) hj]
    -- 5. `nodeLinks`
    · intro p hp atOff hnode
      obtain ⟨hp_pos, hl, hr⟩ := w.nodeLinks p hp atOff hnode
      have hat := (hPermBounds p hp).2.2 atOff hnode
      refine ⟨hp_pos, ?_⟩
      intro j hj
      have hfit_prev : numRounds * (p - 1 + 1) ≤ spec.geometry.height := by unfold numRounds at *; omega
      rw [honestTrace_outLimb w hfit_prev (by unfold digestLimbs at hj; omega), hdir p hp]
      rcases w.dirsValid p hp with hd0 | hd1
      · simp only [hd0, ↓reduceIte]
        have h1 : atOff + 2 * j < rateBytes := by unfold digestLimbs at hj; omega
        have h2 : atOff + 2 * j + 1 < rateBytes := by unfold digestLimbs at hj; omega
        rw [honestTrace_blockByte w hp h1, honestTrace_blockByte w hp h2,
            show atOff + 2 * j + 1 = atOff + (2 * j + 1) by omega,
            hl hd0 (2 * j) (by unfold digestLimbs at hj; omega),
            hl hd0 (2 * j + 1) (by unfold digestLimbs at hj; omega)]
        dsimp only [honestOutState]
        rw [pairLE_squeezeDigest (keccakFLimbs_valid _) hj]
      · simp only [hd1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        have h1 : atOff + 32 + 2 * j < rateBytes := by unfold digestLimbs at hj; omega
        have h2 : atOff + 32 + 2 * j + 1 < rateBytes := by unfold digestLimbs at hj; omega
        rw [honestTrace_blockByte w hp h1, honestTrace_blockByte w hp h2,
            show atOff + 32 + 2 * j + 1 = atOff + 32 + (2 * j + 1) by omega,
            hr hd1 (2 * j) (by unfold digestLimbs at hj; omega),
            hr hd1 (2 * j + 1) (by unfold digestLimbs at hj; omega)]
        dsimp only [honestOutState]
        rw [pairLE_squeezeDigest (keccakFLimbs_valid _) hj]
    -- 6. `pubOutputs`
    · intro p hp dst hout j hj
      have hfit_p : numRounds * (p + 1) ≤ spec.geometry.height := by unfold numRounds at *; omega
      rw [honestTrace_outLimb w hfit_p (by unfold digestLimbs at hj; omega),
          show dst + 2 * j + 1 = dst + (2 * j + 1) by omega,
          w.pubOutputs p hp dst hout (2 * j) (by unfold digestLimbs at hj; omega),
          w.pubOutputs p hp dst hout (2 * j + 1) (by unfold digestLimbs at hj; omega)]
      dsimp only [honestOutState]
      rw [pairLE_squeezeDigest (keccakFLimbs_valid _) hj]
    -- 7. `carriedOutputs`
    · intro p hp co hout j hj
      have hfit_p : numRounds * (p + 1) ≤ spec.geometry.height := by unfold numRounds at *; omega
      obtain ⟨hgate_bit, hco⟩ := w.carriedOutputs p hp co hout
      rw [honestTrace_outLimb w hfit_p (by unfold digestLimbs at hj; omega)]
      cases hg : co.gate with
      | none =>
        simp only [hg] at hco
        dsimp only []
        have h1 : carryBase + co.col + 2 * j = carryBase + (co.col + 2 * j) := by omega
        have h2 : carryBase + co.col + 2 * j + 1 = carryBase + (co.col + (2 * j + 1)) := by omega
        rw [h2, h1, hcarry, hcarry,
            hco trivial (2 * j) (by unfold digestLimbs at hj; omega),
            hco trivial (2 * j + 1) (by unfold digestLimbs at hj; omega)]
        dsimp only [honestOutState]
        rw [pairLE_squeezeDigest (keccakFLimbs_valid _) hj]
        have hlt : keccakFLimbs (honestPreState spec w.blocks p) j < modulus := by
          have := keccakFLimbs_valid (honestPreState spec w.blocks p) j (by unfold digestLimbs at hj; omega)
          unfold modulus; omega
        rw [(fSub_eq_zero_iff hlt hlt).mpr rfl, Nat.mul_zero, Nat.zero_mod]
      | some g =>
        simp only [hg] at hgate_bit hco
        dsimp only []
        rw [hcarry]
        rcases hgate_bit with hg0 | hg1
        · rw [hg0, Nat.zero_mul, Nat.zero_mod]
        · rw [hg1]
          have h1 : carryBase + co.col + 2 * j = carryBase + (co.col + 2 * j) := by omega
          have h2 : carryBase + co.col + 2 * j + 1 = carryBase + (co.col + (2 * j + 1)) := by omega
          rw [h2, h1, hcarry, hcarry,
              hco hg1 (2 * j) (by unfold digestLimbs at hj; omega),
              hco hg1 (2 * j + 1) (by unfold digestLimbs at hj; omega)]
          dsimp only [honestOutState]
          rw [pairLE_squeezeDigest (keccakFLimbs_valid _) hj]
          have hlt : keccakFLimbs (honestPreState spec w.blocks p) j < modulus := by
            have := keccakFLimbs_valid (honestPreState spec w.blocks p) j (by unfold digestLimbs at hj; omega)
            unfold modulus; omega
          rw [(fSub_eq_zero_iff hlt hlt).mpr rfl, Nat.mul_zero, Nat.zero_mod]
    -- 8. `carriedStable`
    · intro r _ c _; rw [hcarry, hcarry]
    -- 9. `zeroCarried`
    · intro c hc; rw [hcarry]; exact w.zeroCarried c hc
    -- 10. `switchSat`
    · intro sw hsw
      rw [hsw] at hSwWf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hSwWf
      obtain ⟨hbit, hnz_b, hinv⟩ := w.switch sw hsw
      refine ⟨?_, ?_⟩
      · rw [hcarry]
        rcases hbit with h0 | h1; rw [h0]; exact isBit_zero; rw [h1]; exact isBit_one
      · rw [hcarry]
        rcases hbit with h0 | h1
        · rw [h0, Nat.zero_mul, Nat.zero_mod]
        · obtain ⟨⟨k, hk, hkne⟩, hinv_eq⟩ := hinv h1
          have hsum_eq : sumN (fun k => t 0 (carryBase + sw.nonzero + k)) sw.nonzeroLen =
              sumN (fun k => w.carried (sw.nonzero + k)) sw.nonzeroLen := by
            apply sumN_congr
            intro i _
            rw [show carryBase + sw.nonzero + i = carryBase + (sw.nonzero + i) by omega, hcarry]
          have hsum_pos : 0 < sumN (fun k => w.carried (sw.nonzero + k)) sw.nonzeroLen := by
            apply Classical.byContradiction
            intro hle
            have hz : sumN (fun k => w.carried (sw.nonzero + k)) sw.nonzeroLen = 0 := by omega
            exact hkne (sumN_eq_zero_iff.mp hz k hk)
          have hsum_lt : sumN (fun k => w.carried (sw.nonzero + k)) sw.nonzeroLen < modulus :=
            Nat.lt_of_le_of_lt (sumN_le hnz_b) hSwWf.2
          rw [h1, hsum_eq, hcarry, hinv_eq, babybearInv_mul hsum_pos hsum_lt]
          rw [(fSub_eq_zero_iff (by unfold modulus; decide) (by unfold modulus; decide)).mpr rfl]
          decide
    -- 11. `conservationSat`
    · intro cons hcons
      obtain ⟨vWord, remWord, hv, hrem, hout_z, hfee_z, hv_t, hrem_t, heq_nat, hcar_bits⟩ :=
        w.conservation cons hcons
      rw [hcons] at hConsWf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hConsWf
      have ho : validAmountWord (fun i => pv (cons.out + i)) :=
        ⟨hout_z, fun i hi => w.pvBytes (cons.out + i) (by omega)⟩
      have hf : validAmountWord (fun i => pv (cons.fee + i)) :=
        ⟨hfee_z, fun i hi => w.pvBytes (cons.fee + i) (by omega)⟩
      obtain ⟨hc6, hlimb_eq⟩ := consCarry_exact hv ho hrem hf heq_nat
      have hcarry_val : ∀ j ≤ 6, carryValOf t cons.carries j =
          consCarry (fun i => pv (cons.out + i)) remWord (fun i => pv (cons.fee + i)) j := by
        intro j hj
        unfold carryValOf
        by_cases h0 : j = 0
        · simp [h0, consCarry]
        by_cases h6 : j = 6
        · simp [h6, hc6]
        · simp only [show ¬(j = 0 ∨ j = 6) by omega, ↓reduceIte]
          have e1 : carryBase + cons.carries + 2 * (j - 1) = carryBase + (cons.carries + 2 * (j - 1)) := by omega
          have e2 : carryBase + cons.carries + 2 * (j - 1) + 1 = carryBase + (cons.carries + 2 * (j - 1) + 1) := by omega
          rw [e2, e1, hcarry, hcarry, (hcar_bits j (by omega) (by omega)).1, (hcar_bits j (by omega) (by omega)).2]
          exact (carryBits_valid (consCarry_le_two ho hrem hf j hj)).2.2.2
      refine ⟨?_, ?_⟩
      · intro j hj1 hj6
        have e1 : carryBase + cons.carries + 2 * (j - 1) = carryBase + (cons.carries + 2 * (j - 1)) := by omega
        have e2 : carryBase + cons.carries + 2 * (j - 1) + 1 = carryBase + (cons.carries + 2 * (j - 1) + 1) := by omega
        rw [e2, e1, hcarry, hcarry, (hcar_bits j hj1 hj6).1, (hcar_bits j hj1 hj6).2]
        have hcv := carryBits_valid (consCarry_le_two ho hrem hf j (by omega))
        exact ⟨hcv.1, hcv.2.1, hcv.2.2.1⟩
      · intro j hj
        rw [show carryBase + cons.remainder + j = carryBase + (cons.remainder + j) by omega,
            show carryBase + cons.v + j = carryBase + (cons.v + j) by omega,
            hcarry, hcarry, hv_t j hj, hrem_t j hj, hcarry_val j (by omega), hcarry_val (j + 1) (by omega)]
        rw [hlimb_eq j hj]
    -- 12. `orderingSat`
    · intro ord hord
      rw [hord] at hOrdWf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOrdWf
      obtain ⟨hval_fit, hnext_fit, hlt_low, hlt_high⟩ := w.ordering ord hord
      let marker := squeezeDigest (honestOutState spec w.blocks ord.markerPerm)
      let low := fun i => w.blocks (ord.markerPerm + 1) (ord.valueAt + i)
      let next := fun i => w.blocks (ord.markerPerm + 1) (ord.nextAt + i)
      have hlow_lt : ∀ i < 32, low i < 256 := fun i hi => w.blocksValid (ord.markerPerm + 1) hOrdWf.1 (ord.valueAt + i) (by omega)
      have hnext_lt : ∀ i < 32, next i < 256 := fun i hi => w.blocksValid (ord.markerPerm + 1) hOrdWf.1 (ord.nextAt + i) (by omega)
      have hmk_lt : ∀ i < 32, marker i < 256 := squeezeDigest_valid _
      have hord_bit : ∀ z < numBits, blockBit t (lastRow ord.markerPerm) z = orderingWitnessBit low marker next z := by
        intro z hz
        unfold blockBit t buildHonestTrace lastRow
        have h1 : ¬(bitsBase + z < numKeccakCols) := by unfold bitsBase numKeccakCols; omega
        have h2 : bitsBase + z < dirCol := by unfold bitsBase dirCol numBits at *; omega
        have hdiv : (numRounds * ord.markerPerm + 23) / numRounds = ord.markerPerm := by unfold numRounds; omega
        have hmod : (numRounds * ord.markerPerm + 23) % numRounds = 23 := by unfold numRounds; omega
        simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left, hdiv, hmod, show (23 : Nat) ≠ 0 by decide, hord]
        rfl
      have hord_mk : ∀ i < 32, blockByte t (lastRow ord.markerPerm) (ordMarkerBit / 8 + i) = marker i := by
        intro i hi
        unfold blockByte packByte ordMarkerBit
        rw [show packBits (fun z => blockBit t (lastRow ord.markerPerm) (8 * (0 / 8 + i) + z)) 8 =
            packBits (fun z => (marker i / 2 ^ z) % 2) 8 from
          packBits_congr (fun z hz => by
            rw [hord_bit _ (by unfold numBits; omega)]
            unfold orderingWitnessBit
            have hlt : 8 * (0 / 8 + i) + z < 256 := by omega
            have hd : (8 * (0 / 8 + i) + z) / 8 = i := by omega
            have hm : (8 * (0 / 8 + i) + z) % 8 = z := by omega
            simp only [hlt, ↓reduceIte, hd, hm])]
        exact packByte_extract (hmk_lt i hi)
      have hord_ld : ∀ i < 32, blockByte t (lastRow ord.markerPerm) (ordLowDiffBit / 8 + i) = subDiffVec low marker i := by
        intro i hi
        unfold blockByte packByte ordLowDiffBit
        rw [show packBits (fun z => blockBit t (lastRow ord.markerPerm) (8 * (256 / 8 + i) + z)) 8 =
            packBits (fun z => (subDiffVec low marker i / 2 ^ z) % 2) 8 from
          packBits_congr (fun z hz => by
            rw [hord_bit _ (by unfold numBits; omega)]
            unfold orderingWitnessBit
            have h1 : ¬(8 * (256 / 8 + i) + z < 256) := by omega
            have h2 : 8 * (256 / 8 + i) + z < 512 := by omega
            have hd : (8 * (256 / 8 + i) + z - 256) / 8 = i := by omega
            have hm : (8 * (256 / 8 + i) + z - 256) % 8 = z := by omega
            simp only [h1, h2, ↓reduceIte, hd, hm])]
        exact packByte_extract ((subWitness_valid hlow_lt hmk_lt).1 i hi)
      have hord_hd : ∀ i < 32, blockByte t (lastRow ord.markerPerm) (ordHighDiffBit / 8 + i) = subDiffVec marker next i := by
        intro i hi
        unfold blockByte packByte ordHighDiffBit
        rw [show packBits (fun z => blockBit t (lastRow ord.markerPerm) (8 * (544 / 8 + i) + z)) 8 =
            packBits (fun z => (subDiffVec marker next i / 2 ^ z) % 2) 8 from
          packBits_congr (fun z hz => by
            rw [hord_bit _ (by unfold numBits; omega)]
            unfold orderingWitnessBit
            have h1 : ¬(8 * (544 / 8 + i) + z < 256) := by omega
            have h2 : ¬(8 * (544 / 8 + i) + z < 512) := by omega
            have h3 : ¬(8 * (544 / 8 + i) + z < 544) := by omega
            have h4 : 8 * (544 / 8 + i) + z < 800 := by omega
            have hd : (8 * (544 / 8 + i) + z - 544) / 8 = i := by omega
            have hm : (8 * (544 / 8 + i) + z - 544) % 8 = z := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte, hd, hm])]
        exact packByte_extract ((subWitness_valid hmk_lt hnext_lt).1 i hi)
      have hord_lb : ∀ i, (if i < 32 then blockBit t (lastRow ord.markerPerm) (ordLowBorrowBit + i) else 0) =
          subBorrowVec low marker i := by
        intro i
        by_cases hi : i < 32
        · simp only [hi, ↓reduceIte]
          rw [hord_bit _ (by unfold ordLowBorrowBit numBits; omega)]
          unfold orderingWitnessBit ordLowBorrowBit
          simp only [show ¬(512 + i < 256) by omega, show ¬(512 + i < 512) by omega,
                     show 512 + i < 544 by omega, ↓reduceIte, show 512 + i - 512 = i by omega]
        · simp only [hi, ↓reduceIte]; unfold subBorrowVec; simp [hi]
      have hord_hb : ∀ i, (if i < 32 then blockBit t (lastRow ord.markerPerm) (ordHighBorrowBit + i) else 0) =
          subBorrowVec marker next i := by
        intro i
        by_cases hi : i < 32
        · simp only [hi, ↓reduceIte]
          rw [hord_bit _ (by unfold ordHighBorrowBit numBits; omega)]
          unfold orderingWitnessBit ordHighBorrowBit
          simp only [show ¬(800 + i < 256) by omega, show ¬(800 + i < 512) by omega,
                     show ¬(800 + i < 544) by omega, show ¬(800 + i < 800) by omega,
                     show 800 + i < 832 by omega, ↓reduceIte, show 800 + i - 800 = i by omega]
        · simp only [hi, ↓reduceIte]; unfold subBorrowVec; simp [hi]
      have hord_zn : blockBit t (lastRow ord.markerPerm) ordZeroNextBit = if sumN next 32 = 0 then 1 else 0 := by
        rw [hord_bit _ (by unfold ordZeroNextBit numBits; decide)]
        unfold orderingWitnessBit ordZeroNextBit
        simp only [show ¬(832 < 256) by decide, show ¬(832 < 512) by decide,
                   show ¬(832 < 544) by decide, show ¬(832 < 800) by decide,
                   show ¬(832 < 832) by decide, ↓reduceIte]
      have hval_eq : ∀ i < 32, blockByte t (firstRow (ord.markerPerm + 1)) (ord.valueAt + i) = low i :=
        fun i hi => honestTrace_blockByte w hOrdWf.1 (by omega)
      have hnxt_eq : ∀ i < 32, blockByte t (firstRow (ord.markerPerm + 1)) (ord.nextAt + i) = next i :=
        fun i hi => honestTrace_blockByte w hOrdWf.1 (by omega)
      dsimp only []
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        have hfit_m : numRounds * (ord.markerPerm + 1) ≤ spec.geometry.height := by unfold numRounds at *; omega
        rw [honestTrace_outLimb w hfit_m (by unfold digestLimbs at hj; omega),
            hord_mk (2 * j) (by unfold digestLimbs at hj; omega),
            hord_mk (2 * j + 1) (by unfold digestLimbs at hj; omega)]
        dsimp only [marker, honestOutState]
        rw [pairLE_squeezeDigest (keccakFLimbs_valid _) hj]
      · intro i hi
        rw [hval_eq i hi, hord_mk i hi, hord_ld i hi, hord_lb i, hord_lb (i + 1)]
        exact (subWitness_valid hlow_lt hmk_lt).2 i hi
      · rw [hord_lb 0]
        exact (subBorrowVec_zero_iff_lt hlow_lt hmk_lt).mpr hlt_low
      · intro i hi
        rw [hord_mk i hi, hnxt_eq i hi, hord_hd i hi, hord_hb i, hord_hb (i + 1)]
        exact (subWitness_valid hmk_lt hnext_lt).2 i hi
      · rw [hord_zn, sumN_congr hnxt_eq]
        by_cases hz : sumN next 32 = 0
        · simp [hz]
        · simp [hz]
      · rw [hord_zn, hord_hb 0]
        by_cases hz : sumN next 32 = 0
        · simp [hz]
        · simp only [hz, ↓reduceIte, Nat.sub_zero, Nat.one_mul]
          rcases hlt_high with hlt | hall0
          · rw [(subBorrowVec_zero_iff_lt hmk_lt hnext_lt).mpr hlt]; decide
          · exact absurd (sumN_eq_zero_iff.mpr hall0) hz
  refine ⟨hSat, ?_, ?_, hdir, fun r _ c _ => hcarry r c⟩
  · intro p hp i hi
    exact honestTrace_outLimb w (by unfold numRounds at *; omega) hi
  · intro p hp i hi
    exact honestTrace_blockByte w hp hi

-- Concrete C1 corollaries for all 7 Ghost statements!
theorem coinRevealV1_C1_complete {pv : Nat → Nat} (w : HonestWitness coinRevealV1Spec pv) :
    FullTraceSat coinRevealV1Spec (buildHonestTrace coinRevealV1Spec pv w) pv :=
  (honestTrace_C1_complete all7_specs_wellFormed.1 w).1

theorem coinRevealV2_C1_complete {pv : Nat → Nat} (w : HonestWitness coinRevealV2Spec pv) :
    FullTraceSat coinRevealV2Spec (buildHonestTrace coinRevealV2Spec pv w) pv :=
  (honestTrace_C1_complete all7_specs_wellFormed.2.1 w).1

theorem dataReveal_C1_complete {pv : Nat → Nat} (w : HonestWitness dataRevealSpec pv) :
    FullTraceSat dataRevealSpec (buildHonestTrace dataRevealSpec pv w) pv :=
  (honestTrace_C1_complete all7_specs_wellFormed.2.2.1 w).1

theorem dataHold_C1_complete {pv : Nat → Nat} (w : HonestWitness dataHoldSpec pv) :
    FullTraceSat dataHoldSpec (buildHonestTrace dataHoldSpec pv w) pv :=
  (honestTrace_C1_complete all7_specs_wellFormed.2.2.2.1 w).1

theorem policyReveal_C1_complete {pv : Nat → Nat} (w : HonestWitness policyRevealSpec pv) :
    FullTraceSat policyRevealSpec (buildHonestTrace policyRevealSpec pv w) pv :=
  (honestTrace_C1_complete all7_specs_wellFormed.2.2.2.2.1 w).1

theorem knowAction_C1_complete {pv : Nat → Nat} (w : HonestWitness knowActionSpec pv) :
    FullTraceSat knowActionSpec (buildHonestTrace knowActionSpec pv w) pv :=
  (honestTrace_C1_complete all7_specs_wellFormed.2.2.2.2.2.1 w).1

theorem knowPreimage_C1_complete {pv : Nat → Nat} (w : HonestWitness knowPreimageSpec pv) :
    FullTraceSat knowPreimageSpec (buildHonestTrace knowPreimageSpec pv w) pv :=
  (honestTrace_C1_complete all7_specs_wellFormed.2.2.2.2.2.2 w).1

end Ghost.Circuits

#print axioms Ghost.Circuits.babybearInv_mul
#print axioms Ghost.Circuits.consCarry_exact
#print axioms Ghost.Circuits.all7_specs_wellFormed
#print axioms Ghost.Circuits.honestTrace_C1_complete
#print axioms Ghost.Circuits.coinRevealV1_C1_complete
#print axioms Ghost.Circuits.coinRevealV2_C1_complete
#print axioms Ghost.Circuits.dataReveal_C1_complete
#print axioms Ghost.Circuits.dataHold_C1_complete
#print axioms Ghost.Circuits.policyReveal_C1_complete
#print axioms Ghost.Circuits.knowAction_C1_complete
#print axioms Ghost.Circuits.knowPreimage_C1_complete
