/- Formalization of Plonky3's 24-round Keccak-f[1600] AIR (`p3_keccak_air::KeccakAir`)
   over BabyBear (`modulus = 2013265921`).

   Proves both soundness (any 24-row block satisfying the round flags, theta/rho/pi/chi/iota
   intra-row constraints, and non-final transition constraints computes exact `keccakFLimbs`)
   and completeness (the honest witness generator satisfies every KeccakAir constraint across
   an arbitrary trace height `H`, including filler permutations and trailing tail rows). -/
import FieldArith

namespace Ghost.Circuits

abbrev Trace := Nat → Nat → Nat
abbrev BitState := Nat → Nat → Nat → Nat
abbrev LimbState := Nat → Nat

def limbIdx (y x l : Nat) : Nat := 4 * (5 * y + x) + l

def validBitState (bs : BitState) : Prop :=
  ∀ y < 5, ∀ x < 5, ∀ z < 64, bs y x z ≤ 1

def validLimbState (ls : LimbState) : Prop :=
  ∀ i < 100, ls i < 65536

def bitsToLimbs (bs : BitState) : LimbState :=
  fun i => packLimb (fun k => bs ((i / 4) / 5) ((i / 4) % 5) ((i % 4) * 16 + k))

def limbsToBits (ls : LimbState) : BitState :=
  fun y x z => (ls (limbIdx y x (z / 16)) / 2 ^ (z % 16)) % 2

theorem bitsToLimbs_valid {bs : BitState} (h : validBitState bs) : validLimbState (bitsToLimbs bs) := by
  intro i hi
  unfold bitsToLimbs
  exact packLimb_lt (fun k hk => h ((i / 4) / 5) (by omega) ((i / 4) % 5) (by omega) ((i % 4) * 16 + k) (by omega))

theorem limbsToBits_valid (ls : LimbState) : validBitState (limbsToBits ls) := by
  intro y _ x _ z _
  unfold limbsToBits
  omega

theorem limbsToBits_bitsToLimbs {bs : BitState} (h : validBitState bs)
    {y x z : Nat} (hy : y < 5) (hx : x < 5) (hz : z < 64) :
    limbsToBits (bitsToLimbs bs) y x z = bs y x z := by
  unfold limbsToBits bitsToLimbs limbIdx packLimb
  have h1 : (4 * (5 * y + x) + z / 16) / 4 = 5 * y + x := by omega
  have h2 : (5 * y + x) / 5 = y := by omega
  have h3 : (5 * y + x) % 5 = x := by omega
  have h4 : (4 * (5 * y + x) + z / 16) % 4 = z / 16 := by omega
  rw [h1, h2, h3, h4]
  have hb : ∀ k < 16, bs y x (z / 16 * 16 + k) ≤ 1 := fun k hk => h y hy x hx _ (by omega)
  rw [packBits_bit hb (show z % 16 < 16 by omega)]
  have hdiv : z / 16 * 16 + z % 16 = z := by omega
  rw [hdiv]

theorem bitsToLimbs_limbsToBits {ls : LimbState} (h : validLimbState ls)
    {i : Nat} (hi : i < 100) :
    bitsToLimbs (limbsToBits ls) i = ls i := by
  unfold bitsToLimbs limbsToBits limbIdx packLimb
  have hcongr : packBits (fun k =>
      (ls (4 * (5 * (i / 4 / 5) + i / 4 % 5) + (i % 4 * 16 + k) / 16) / 2 ^ ((i % 4 * 16 + k) % 16)) % 2) 16 =
      packBits (fun k => (ls i / 2 ^ k) % 2) 16 := by
    apply packBits_congr
    intro k hk
    have hidx : 4 * (5 * (i / 4 / 5) + i / 4 % 5) + (i % 4 * 16 + k) / 16 = i := by omega
    have hmod : (i % 4 * 16 + k) % 16 = k := by omega
    rw [hidx, hmod]
  rw [hcongr]
  exact packBits_extract_bit (show ls i < 2 ^ 16 from h i hi)

theorem bitsToLimbs_congr {bs₁ bs₂ : BitState}
    (h : ∀ y < 5, ∀ x < 5, ∀ z < 64, bs₁ y x z = bs₂ y x z) :
    ∀ i < 100, bitsToLimbs bs₁ i = bitsToLimbs bs₂ i := by
  intro i hi
  unfold bitsToLimbs packLimb
  apply packBits_congr
  intro k hk
  exact h ((i / 4) / 5) (by omega) ((i / 4) % 5) (by omega) ((i % 4) * 16 + k) (by omega)

theorem limbsToBits_congr {ls₁ ls₂ : LimbState}
    (h : ∀ i < 100, ls₁ i = ls₂ i) :
    ∀ y < 5, ∀ x < 5, ∀ z < 64, limbsToBits ls₁ y x z = limbsToBits ls₂ y x z := by
  intro y hy x hx z hz
  unfold limbsToBits limbIdx
  rw [h (4 * (5 * y + x) + z / 16) (by omega)]

-- Pure FIPS 202 Keccak-f[1600] round function on bits and limbs.
def keccakRCBit (r z : Nat) : Nat := (keccakRC r / 2 ^ z) % 2

theorem keccakRCBit_le_one (r z : Nat) : keccakRCBit r z ≤ 1 := by
  unfold keccakRCBit; omega

def thetaCol (bs : BitState) (x z : Nat) : Nat :=
  bitXor5 (bs 0 x z) (bs 1 x z) (bs 2 x z) (bs 3 x z) (bs 4 x z)

def thetaD (bs : BitState) (x z : Nat) : Nat :=
  bitXor (thetaCol bs ((x + 4) % 5) z) (thetaCol bs ((x + 1) % 5) ((z + 63) % 64))

def thetaBits (bs : BitState) : BitState :=
  fun y x z => bitXor (bs y x z) (thetaD bs x z)

def rhoPiBits (ap : BitState) : BitState :=
  fun y x z =>
    let s := (x + 3 * y) % 5
    ap x s ((z + 64 - keccakRot s x) % 64)

def chiBits (b : BitState) : BitState :=
  fun y x z => bitXor (bitAndn (b y ((x + 1) % 5) z) (b y ((x + 2) % 5) z)) (b y x z)

def iotaBits (r : Nat) (app : BitState) : BitState :=
  fun y x z => if y = 0 ∧ x = 0 then bitXor (keccakRCBit r z) (app 0 0 z) else app y x z

def keccakRoundBits (r : Nat) (bs : BitState) : BitState :=
  iotaBits r (chiBits (rhoPiBits (thetaBits bs)))

theorem thetaCol_le_one {bs : BitState} (h : validBitState bs) {x z : Nat} (hx : x < 5) (hz : z < 64) :
    thetaCol bs x z ≤ 1 :=
  bitXor5_le_one (h 0 (by decide) x hx z hz) (h 1 (by decide) x hx z hz)
    (h 2 (by decide) x hx z hz) (h 3 (by decide) x hx z hz) (h 4 (by decide) x hx z hz)

theorem thetaD_le_one {bs : BitState} (h : validBitState bs) {x z : Nat} (hz : z < 64) :
    thetaD bs x z ≤ 1 :=
  bitXor_le_one (thetaCol_le_one h (Nat.mod_lt _ (by decide)) hz)
    (thetaCol_le_one h (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))

theorem thetaBits_valid {bs : BitState} (h : validBitState bs) : validBitState (thetaBits bs) :=
  fun y hy x hx z hz => bitXor_le_one (h y hy x hx z hz) (thetaD_le_one h hz)

theorem rhoPiBits_valid {ap : BitState} (h : validBitState ap) : validBitState (rhoPiBits ap) := by
  intro y _ x hx z _
  unfold rhoPiBits
  exact h x hx ((x + 3 * y) % 5) (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))

theorem chiBits_valid {b : BitState} (h : validBitState b) : validBitState (chiBits b) := by
  intro y hy x hx z hz
  unfold chiBits
  exact bitXor_le_one
    (bitAndn_le_one (h y hy _ (Nat.mod_lt _ (by decide)) z hz) (h y hy _ (Nat.mod_lt _ (by decide)) z hz))
    (h y hy x hx z hz)

theorem iotaBits_valid (r : Nat) {app : BitState} (h : validBitState app) :
    validBitState (iotaBits r app) := by
  intro y hy x hx z hz
  unfold iotaBits
  split
  · exact bitXor_le_one (keccakRCBit_le_one r z) (h 0 (by decide) 0 (by decide) z hz)
  · exact h y hy x hx z hz

theorem keccakRoundBits_valid (r : Nat) {bs : BitState} (h : validBitState bs) :
    validBitState (keccakRoundBits r bs) :=
  iotaBits_valid r (chiBits_valid (rhoPiBits_valid (thetaBits_valid h)))

def keccakRoundLimbs (r : Nat) (ls : LimbState) : LimbState :=
  bitsToLimbs (keccakRoundBits r (limbsToBits ls))

theorem keccakRoundLimbs_valid (r : Nat) (ls : LimbState) :
    validLimbState (keccakRoundLimbs r ls) :=
  bitsToLimbs_valid (keccakRoundBits_valid r (limbsToBits_valid ls))

theorem keccakRoundLimbs_congr (r : Nat) {ls₁ ls₂ : LimbState}
    (h : ∀ i < 100, ls₁ i = ls₂ i) :
    ∀ i < 100, keccakRoundLimbs r ls₁ i = keccakRoundLimbs r ls₂ i := by
  have hb := limbsToBits_congr h
  have hth : ∀ y < 5, ∀ x < 5, ∀ z < 64,
      thetaBits (limbsToBits ls₁) y x z = thetaBits (limbsToBits ls₂) y x z := by
    intro y hy x hx z hz
    unfold thetaBits thetaD thetaCol
    rw [hb y hy x hx z hz]
    have h1 := fun j hj => hb j hj ((x + 4) % 5) (Nat.mod_lt _ (by decide)) z hz
    have h2 := fun j hj => hb j hj ((x + 1) % 5) (Nat.mod_lt _ (by decide)) ((z + 63) % 64) (Nat.mod_lt _ (by decide))
    rw [h1 0 (by decide), h1 1 (by decide), h1 2 (by decide), h1 3 (by decide), h1 4 (by decide),
        h2 0 (by decide), h2 1 (by decide), h2 2 (by decide), h2 3 (by decide), h2 4 (by decide)]
  have hrp : ∀ y < 5, ∀ x < 5, ∀ z < 64,
      rhoPiBits (thetaBits (limbsToBits ls₁)) y x z = rhoPiBits (thetaBits (limbsToBits ls₂)) y x z := by
    intro y _ x hx z _
    unfold rhoPiBits
    exact hth x hx ((x + 3 * y) % 5) (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))
  have hchi : ∀ y < 5, ∀ x < 5, ∀ z < 64,
      chiBits (rhoPiBits (thetaBits (limbsToBits ls₁))) y x z =
      chiBits (rhoPiBits (thetaBits (limbsToBits ls₂))) y x z := by
    intro y hy x hx z hz
    unfold chiBits
    rw [hrp y hy ((x + 1) % 5) (Nat.mod_lt _ (by decide)) z hz,
        hrp y hy ((x + 2) % 5) (Nat.mod_lt _ (by decide)) z hz,
        hrp y hy x hx z hz]
  apply bitsToLimbs_congr
  intro y hy x hx z hz
  unfold keccakRoundBits iotaBits
  split
  · rw [hchi 0 (by decide) 0 (by decide) z hz]
  · exact hchi y hy x hx z hz

def keccakFRounds : Nat → LimbState → LimbState
  | 0, ls => ls
  | k + 1, ls => keccakRoundLimbs k (keccakFRounds k ls)

def keccakFLimbs (ls : LimbState) : LimbState :=
  keccakFRounds numRounds ls

theorem keccakFLimbs_valid (ls : LimbState) : validLimbState (keccakFLimbs ls) :=
  keccakRoundLimbs_valid 23 _

theorem keccakFRounds_congr (n : Nat) {ls₁ ls₂ : LimbState} (h : ∀ i < 100, ls₁ i = ls₂ i) :
    ∀ i < 100, keccakFRounds n ls₁ i = keccakFRounds n ls₂ i := by
  induction n with
  | zero => exact h
  | succ n ih => exact keccakRoundLimbs_congr n ih

theorem keccakFLimbs_congr {ls₁ ls₂ : LimbState} (h : ∀ i < 100, ls₁ i = ls₂ i) :
    ∀ i < 100, keccakFLimbs ls₁ i = keccakFLimbs ls₂ i :=
  keccakFRounds_congr numRounds h

-- KeccakAir column accessors matching `CircuitLayout.lean`.
def stepFlag (t : Trace) (r i : Nat) : Nat := t r (stepFlagsBase + i)
def exportFlag (t : Trace) (r : Nat) : Nat := t r exportCol
def preLimb (t : Trace) (r i : Nat) : Nat := t r (preimageBase + i)
def aLimb (t : Trace) (r i : Nat) : Nat := t r (aBase + i)
def cBit (t : Trace) (r x z : Nat) : Nat := t r (cBase + 64 * x + z)
def cPrimeBit (t : Trace) (r x z : Nat) : Nat := t r (cPrimeBase + 64 * x + z)
def aPrimeBit (t : Trace) (r y x z : Nat) : Nat := t r (aPrimeBase + 64 * (5 * y + x) + z)
def aPPLimb (t : Trace) (r i : Nat) : Nat := t r (aPrimePrimeBase + i)
def aPP00Bit (t : Trace) (r z : Nat) : Nat := t r (aPrimePrime00BitsBase + z)
def outLimb (t : Trace) (r i : Nat) : Nat :=
  if i < 4 then t r (aPrimePrimePrime00LimbsBase + i) else t r (aPrimePrimeBase + i)

-- Round constant sum ∑_{k < 24} step_flags[k] * RC_BITS[k][z] on row `r`.
def rcFlagSum (t : Trace) (r z : Nat) : Nat :=
  sumN (fun k => stepFlag t r k * keccakRCBit k z) numRounds

theorem rcFlagSum_at_round {t : Trace} {r round z : Nat}
    (hround : round < numRounds)
    (hflags : ∀ k < numRounds, stepFlag t r k = if k = round then 1 else 0) :
    rcFlagSum t r z = keccakRCBit round z := by
  unfold rcFlagSum
  have hgen : ∀ n ≤ numRounds,
      sumN (fun k => stepFlag t r k * keccakRCBit k z) n =
      if round < n then keccakRCBit round z else 0 := by
    intro n hn
    induction n with
    | zero => simp [sumN]
    | succ n ih =>
      simp only [sumN]
      rw [ih (by omega), hflags n (by omega)]
      by_cases heq : n = round
      · subst heq
        simp only [↓reduceIte, Nat.lt_irrefl, Nat.zero_add, Nat.one_mul, Nat.lt_succ_self]
      · simp only [heq, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
        by_cases hlt : round < n
        · simp [hlt, show round < n + 1 by omega]
        · simp [hlt, show ¬(round < n + 1) by omega]
  simpa [hround] using hgen numRounds (Nat.le_refl _)

-- Exact `p3_keccak_air::KeccakAir` constraint system on a trace of height `H`,
-- with `is_first_row ↔ r = 0` and `is_transition ↔ r + 1 < H` (no wraparound from H-1 to 0).
structure KeccakAirSat (H : Nat) (t : Trace) : Prop where
  canonical : ∀ r < H, ∀ c < numKeccakCols, t r c < modulus
  -- Round flags (`round_flags.rs`)
  flagFirst0 : 0 < H → stepFlag t 0 0 = 1
  flagFirstRest : 0 < H → ∀ i, 1 ≤ i → i < numRounds → stepFlag t 0 i = 0
  flagTrans : ∀ r, r + 1 < H → ∀ i < numRounds,
    stepFlag t (r + 1) ((i + 1) % numRounds) = stepFlag t r i
  -- Export flag
  exportBool : ∀ r < H, isBit (exportFlag t r)
  exportNotFinal : ∀ r < H,
    ((1 + (modulus - stepFlag t r 23)) * exportFlag t r) % modulus = 0
  -- First-step `preimage = a`
  firstStepPreimage : ∀ r < H, ∀ i < 100,
    (stepFlag t r 0 * fSub (preLimb t r i) (aLimb t r i)) % modulus = 0
  -- Non-final transition: `preimage` constant and `out` chains to `next.a`
  transPreimage : ∀ r, r + 1 < H → ∀ i < 100,
    ((1 + (modulus - stepFlag t r 23)) * fSub (preLimb t r i) (preLimb t (r + 1) i)) % modulus = 0
  transNextA : ∀ r, r + 1 < H → ∀ i < 100,
    ((1 + (modulus - stepFlag t r 23)) * fSub (outLimb t r i) (aLimb t (r + 1) i)) % modulus = 0
  -- Theta C and C'
  cBool : ∀ r < H, ∀ x < 5, ∀ z < 64, isBit (cBit t r x z)
  cPrimeEq : ∀ r < H, ∀ x < 5, ∀ z < 64,
    cPrimeBit t r x z = bitXor3 (cBit t r x z) (cBit t r ((x + 4) % 5) z) (cBit t r ((x + 1) % 5) ((z + 63) % 64))
  -- Theta A' boolean and limb recomposition for A
  aPrimeBool : ∀ r < H, ∀ y < 5, ∀ x < 5, ∀ z < 64, isBit (aPrimeBit t r y x z)
  aRecompose : ∀ r < H, ∀ y < 5, ∀ x < 5, ∀ l < 4,
    aLimb t r (limbIdx y x l) % modulus =
      packLimb (fun k =>
        bitXor (aPrimeBit t r y x (16 * l + k))
               (bitXor (cBit t r x (16 * l + k)) (cPrimeBit t r x (16 * l + k)))) % modulus
  -- Theta parity cubic
  thetaParity : ∀ r < H, ∀ x < 5, ∀ z < 64,
    thetaParityCubic (aPrimeBit t r 0 x z) (aPrimeBit t r 1 x z) (aPrimeBit t r 2 x z)
      (aPrimeBit t r 3 x z) (aPrimeBit t r 4 x z) (cPrimeBit t r x z) = 0
  -- Rho, Pi, Chi -> A''
  chiRecompose : ∀ r < H, ∀ y < 5, ∀ x < 5, ∀ l < 4,
    aPPLimb t r (limbIdx y x l) % modulus =
      packLimb (fun k =>
        chiBits (rhoPiBits (aPrimeBit t r)) y x (16 * l + k)) % modulus
  -- Iota on lane (0, 0)
  aPP00Bool : ∀ r < H, ∀ z < 64, isBit (aPP00Bit t r z)
  aPP00Recompose : ∀ r < H, ∀ l < 4,
    aPPLimb t r (limbIdx 0 0 l) % modulus =
      packLimb (fun k => aPP00Bit t r (16 * l + k)) % modulus
  iotaRecompose : ∀ r < H, ∀ l < 4,
    outLimb t r l % modulus =
      packLimb (fun k => bitXor (rcFlagSum t r (16 * l + k)) (aPP00Bit t r (16 * l + k))) % modulus

-- Theorem 1: Round flags are exact one-hot `r % 24` on EVERY row `r < H`.
theorem stepFlags_exact {H : Nat} {t : Trace} (h : KeccakAirSat H t) :
    ∀ r < H, ∀ i < numRounds, stepFlag t r i = if i = r % numRounds then 1 else 0 := by
  intro r hr
  induction r with
  | zero =>
    intro i hi
    simp only [Nat.zero_mod]
    by_cases h0 : i = 0
    · subst h0; simp [h.flagFirst0 hr]
    · simp [h0, h.flagFirstRest hr i (by omega) hi]
  | succ r ih =>
    intro i hi
    have hprev := ih (by omega)
    let j := (i + numRounds - 1) % numRounds
    have hj : j < numRounds := Nat.mod_lt _ (by decide)
    have hrot : (j + 1) % numRounds = i := by
      unfold j numRounds at *; omega
    have htr := h.flagTrans r hr j hj
    rw [hrot, hprev j hj] at htr
    rw [htr]
    have hiff : j = r % numRounds ↔ i = (r + 1) % numRounds := by
      unfold j numRounds at *; omega
    by_cases heq : i = (r + 1) % numRounds
    · simp [heq, hiff.mpr heq]
    · simp [heq, show j ≠ r % numRounds from fun hc => heq (hiff.mp hc)]

-- Theorem 2: Intra-row theta soundness.
theorem keccakRow_theta_sound {H : Nat} {t : Trace} (h : KeccakAirSat H t) {r : Nat} (hr : r < H) :
    validLimbState (aLimb t r) ∧
    ∀ y < 5, ∀ x < 5, ∀ z < 64,
      aPrimeBit t r y x z = thetaBits (limbsToBits (aLimb t r)) y x z := by
  have hc_bit : ∀ x < 5, ∀ z < 64, cBit t r x z ≤ 1 := by
    intro x hx z hz
    have hc : cBit t r x z < modulus :=
      h.canonical r hr (cBase + 64 * x + z) (by unfold cBase numKeccakCols; omega)
    rcases asBit hc (h.cBool r hr x hx z hz) with e | e <;> omega
  have hcp_bit : ∀ x < 5, ∀ z < 64, cPrimeBit t r x z ≤ 1 := by
    intro x hx z hz
    rw [h.cPrimeEq r hr x hx z hz]
    exact bitXor3_le_one (hc_bit x hx z hz)
      (hc_bit ((x + 4) % 5) (Nat.mod_lt _ (by decide)) z hz)
      (hc_bit ((x + 1) % 5) (Nat.mod_lt _ (by decide)) ((z + 63) % 64) (Nat.mod_lt _ (by decide)))
  have hap_bit : ∀ y < 5, ∀ x < 5, ∀ z < 64, aPrimeBit t r y x z ≤ 1 := by
    intro y hy x hx z hz
    have hc : aPrimeBit t r y x z < modulus :=
      h.canonical r hr (aPrimeBase + 64 * (5 * y + x) + z) (by unfold aPrimeBase numKeccakCols; omega)
    rcases asBit hc (h.aPrimeBool r hr y hy x hx z hz) with e | e <;> omega
  let aBit : BitState := fun y x z =>
    bitXor (aPrimeBit t r y x z) (bitXor (cBit t r x z) (cPrimeBit t r x z))
  have haBit_valid : validBitState aBit := fun y hy x hx z hz =>
    bitXor_le_one (hap_bit y hy x hx z hz) (bitXor_le_one (hc_bit x hx z hz) (hcp_bit x hx z hz))
  have haLimb_eq : ∀ i < 100, aLimb t r i = bitsToLimbs aBit i := by
    intro i hi
    let y := (i / 4) / 5
    let x := (i / 4) % 5
    let l := i % 4
    have hy : y < 5 := by omega
    have hx : x < 5 := by omega
    have hl : l < 4 := by omega
    have hidx : limbIdx y x l = i := by unfold limbIdx y x l; omega
    have heq := h.aRecompose r hr y hy x hx l hl
    rw [hidx] at heq
    have hlt1 : aLimb t r i < modulus := h.canonical r hr (aBase + i) (by unfold aBase numKeccakCols; omega)
    have hlt2 : bitsToLimbs aBit i < modulus := by
      have := bitsToLimbs_valid haBit_valid i hi
      unfold modulus; omega
    have hpack : bitsToLimbs aBit i =
        packLimb (fun k => bitXor (aPrimeBit t r y x (16 * l + k))
          (bitXor (cBit t r x (16 * l + k)) (cPrimeBit t r x (16 * l + k)))) := by
      unfold bitsToLimbs aBit y x l packLimb
      apply packBits_congr
      intro k _
      have : i % 4 * 16 + k = 16 * (i % 4) + k := by omega
      rw [this]
    rw [← hpack] at heq
    exact mod_eq_of_lt_modulus hlt1 hlt2 heq
  have ha_valid : validLimbState (aLimb t r) := fun i hi => by
    rw [haLimb_eq i hi]; exact bitsToLimbs_valid haBit_valid i hi
  have haBit_eq_limbs : ∀ y < 5, ∀ x < 5, ∀ z < 64,
      limbsToBits (aLimb t r) y x z = aBit y x z := by
    intro y hy x hx z hz
    rw [limbsToBits_congr haLimb_eq y hy x hx z hz]
    exact limbsToBits_bitsToLimbs haBit_valid hy hx hz
  have hcp_eq_xor5 : ∀ x < 5, ∀ z < 64,
      cPrimeBit t r x z = bitXor5 (aPrimeBit t r 0 x z) (aPrimeBit t r 1 x z)
        (aPrimeBit t r 2 x z) (aPrimeBit t r 3 x z) (aPrimeBit t r 4 x z) := by
    intro x hx z hz
    exact thetaParity_sound
      (hap_bit 0 (by decide) x hx z hz) (hap_bit 1 (by decide) x hx z hz)
      (hap_bit 2 (by decide) x hx z hz) (hap_bit 3 (by decide) x hx z hz)
      (hap_bit 4 (by decide) x hx z hz) (hcp_bit x hx z hz)
      (h.thetaParity r hr x hx z hz)
  have hc_eq_col : ∀ x < 5, ∀ z < 64, cBit t r x z = thetaCol (limbsToBits (aLimb t r)) x z := by
    intro x hx z hz
    unfold thetaCol
    rw [haBit_eq_limbs 0 (by decide) x hx z hz, haBit_eq_limbs 1 (by decide) x hx z hz,
        haBit_eq_limbs 2 (by decide) x hx z hz, haBit_eq_limbs 3 (by decide) x hx z hz,
        haBit_eq_limbs 4 (by decide) x hx z hz]
    dsimp only [aBit]
    have hm := bitXor_le_one (hc_bit x hx z hz) (hcp_bit x hx z hz)
    rw [bitXor5_shift (hap_bit 0 (by decide) x hx z hz) (hap_bit 1 (by decide) x hx z hz)
          (hap_bit 2 (by decide) x hx z hz) (hap_bit 3 (by decide) x hx z hz)
          (hap_bit 4 (by decide) x hx z hz) hm]
    rw [← hcp_eq_xor5 x hx z hz]
    rw [bitXor_comm (hc_bit x hx z hz) (hcp_bit x hx z hz)]
    rw [bitXor_cancel_left (hcp_bit x hx z hz) (hc_bit x hx z hz)]
  have hcc_eq_D : ∀ x < 5, ∀ z < 64,
      bitXor (cBit t r x z) (cPrimeBit t r x z) = thetaD (limbsToBits (aLimb t r)) x z := by
    intro x hx z hz
    rw [h.cPrimeEq r hr x hx z hz]
    unfold bitXor3 thetaD
    have h1 := hc_bit x hx z hz
    have h2 := hc_bit ((x + 4) % 5) (Nat.mod_lt _ (by decide)) z hz
    have h3 := hc_bit ((x + 1) % 5) (Nat.mod_lt _ (by decide)) ((z + 63) % 64) (Nat.mod_lt _ (by decide))
    rw [bitXor_assoc h1 h2 h3, bitXor_cancel_left h1 (bitXor_le_one h2 h3)]
    rw [hc_eq_col _ (Nat.mod_lt _ (by decide)) z hz,
        hc_eq_col _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))]
  refine ⟨ha_valid, ?_⟩
  intro y hy x hx z hz
  unfold thetaBits
  rw [haBit_eq_limbs y hy x hx z hz, ← hcc_eq_D x hx z hz]
  dsimp only [aBit]
  exact (bitXor_cancel_right (hap_bit y hy x hx z hz) (bitXor_le_one (hc_bit x hx z hz) (hcp_bit x hx z hz))).symm

-- Theorem 3: Full single-round soundness.
theorem keccakRow_sound {H : Nat} {t : Trace} (h : KeccakAirSat H t) {r : Nat} (hr : r < H) :
    validLimbState (aLimb t r) ∧
    ∀ i < 100, outLimb t r i = keccakRoundLimbs (r % numRounds) (aLimb t r) i := by
  obtain ⟨ha_valid, htheta⟩ := keccakRow_theta_sound h hr
  have hflags := stepFlags_exact h r hr
  have hround_lt : r % numRounds < numRounds := Nat.mod_lt _ (by decide)
  let chiSt : BitState := chiBits (rhoPiBits (thetaBits (limbsToBits (aLimb t r))))
  have hchi_valid : validBitState chiSt :=
    chiBits_valid (rhoPiBits_valid (thetaBits_valid (limbsToBits_valid (aLimb t r))))
  have hchi_eq : ∀ y < 5, ∀ x < 5, ∀ z < 64,
      chiBits (rhoPiBits (aPrimeBit t r)) y x z = chiSt y x z := by
    intro y _ x hx z _
    dsimp only [chiSt]
    unfold chiBits rhoPiBits
    have h1 := htheta ((x + 1) % 5) (Nat.mod_lt _ (by decide))
      (((x + 1) % 5 + 3 * y) % 5) (Nat.mod_lt _ (by decide))
      ((z + 64 - keccakRot (((x + 1) % 5 + 3 * y) % 5) ((x + 1) % 5)) % 64) (Nat.mod_lt _ (by decide))
    have h2 := htheta ((x + 2) % 5) (Nat.mod_lt _ (by decide))
      (((x + 2) % 5 + 3 * y) % 5) (Nat.mod_lt _ (by decide))
      ((z + 64 - keccakRot (((x + 2) % 5 + 3 * y) % 5) ((x + 2) % 5)) % 64) (Nat.mod_lt _ (by decide))
    have h3 := htheta x hx
      ((x + 3 * y) % 5) (Nat.mod_lt _ (by decide))
      ((z + 64 - keccakRot ((x + 3 * y) % 5) x) % 64) (Nat.mod_lt _ (by decide))
    dsimp only []
    rw [h1, h2, h3]
  have happ_eq : ∀ i < 100, aPPLimb t r i = bitsToLimbs chiSt i := by
    intro i hi
    let y := (i / 4) / 5
    let x := (i / 4) % 5
    let l := i % 4
    have hy : y < 5 := by omega
    have hx : x < 5 := by omega
    have hl : l < 4 := by omega
    have hidx : limbIdx y x l = i := by unfold limbIdx y x l; omega
    have heq := h.chiRecompose r hr y hy x hx l hl
    rw [hidx] at heq
    have hlt1 : aPPLimb t r i < modulus := h.canonical r hr (aPrimePrimeBase + i) (by unfold aPrimePrimeBase numKeccakCols; omega)
    have hlt2 : bitsToLimbs chiSt i < modulus := by
      have := bitsToLimbs_valid hchi_valid i hi
      unfold modulus; omega
    have hpack : bitsToLimbs chiSt i =
        packLimb (fun k => chiBits (rhoPiBits (aPrimeBit t r)) y x (16 * l + k)) := by
      unfold bitsToLimbs packLimb y x l
      apply packBits_congr
      intro k hk
      have : i % 4 * 16 + k = 16 * (i % 4) + k := by omega
      rw [this]
      exact (hchi_eq _ hy _ hx _ (by omega)).symm
    rw [← hpack] at heq
    exact mod_eq_of_lt_modulus hlt1 hlt2 heq
  have happ00_bit : ∀ z < 64, aPP00Bit t r z ≤ 1 := by
    intro z hz
    have hc : aPP00Bit t r z < modulus :=
      h.canonical r hr (aPrimePrime00BitsBase + z) (by unfold aPrimePrime00BitsBase numKeccakCols; omega)
    rcases asBit hc (h.aPP00Bool r hr z hz) with e | e <;> omega
  have happ00_eq : ∀ z < 64, aPP00Bit t r z = chiSt 0 0 z := by
    intro z hz
    let l := z / 16
    have hl : l < 4 := by omega
    have hrec := h.aPP00Recompose r hr l hl
    have hidx : limbIdx 0 0 l = l := by unfold limbIdx; omega
    rw [hidx, happ_eq l (by omega)] at hrec
    have hpack : bitsToLimbs chiSt l = packLimb (fun k => chiSt 0 0 (16 * l + k)) := by
      unfold bitsToLimbs packLimb
      apply packBits_congr
      intro k _
      have h1 : l / 4 / 5 = 0 := by omega
      have h2 : l / 4 % 5 = 0 := by omega
      have h3 : l % 4 * 16 + k = 16 * l + k := by omega
      rw [h1, h2, h3]
    rw [hpack] at hrec
    have hinj := packBits_mod_inj (n := 16) (by unfold modulus; decide)
      (fun k hk => hchi_valid 0 (by decide) 0 (by decide) (16 * l + k) (by omega))
      (fun k hk => happ00_bit (16 * l + k) (by omega))
      hrec (z % 16) (by omega)
    have hdiv : 16 * l + z % 16 = z := by unfold l; omega
    rw [hdiv] at hinj
    exact hinj.symm
  refine ⟨ha_valid, ?_⟩
  intro i hi
  unfold keccakRoundLimbs keccakRoundBits
  by_cases hi4 : i < 4
  · have heq := h.iotaRecompose r hr i hi4
    have hlt1 : outLimb t r i < modulus := by
      unfold outLimb
      simp only [hi4, ↓reduceIte]
      exact h.canonical r hr (aPrimePrimePrime00LimbsBase + i) (by unfold aPrimePrimePrime00LimbsBase numKeccakCols; omega)
    have hlt2 : bitsToLimbs (iotaBits (r % numRounds) chiSt) i < modulus := by
      have := bitsToLimbs_valid (iotaBits_valid (r % numRounds) hchi_valid) i hi
      unfold modulus; omega
    have hpack : bitsToLimbs (iotaBits (r % numRounds) chiSt) i =
        packLimb (fun k => bitXor (rcFlagSum t r (16 * i + k)) (aPP00Bit t r (16 * i + k))) := by
      unfold bitsToLimbs packLimb
      apply packBits_congr
      intro k hk
      have h1 : i / 4 / 5 = 0 := by omega
      have h2 : i / 4 % 5 = 0 := by omega
      have h3 : i % 4 * 16 + k = 16 * i + k := by omega
      rw [h1, h2, h3]
      simp only [iotaBits, and_self, ↓reduceIte]
      rw [rcFlagSum_at_round hround_lt hflags, happ00_eq (16 * i + k) (by omega)]
    rw [← hpack] at heq
    exact mod_eq_of_lt_modulus hlt1 hlt2 heq
  · have hout : outLimb t r i = aPPLimb t r i := by
      unfold outLimb aPPLimb; simp [hi4]
    rw [hout, happ_eq i hi]
    unfold bitsToLimbs packLimb
    apply packBits_congr
    intro k _
    have hne : ¬((i / 4) / 5 = 0 ∧ (i / 4) % 5 = 0) := by omega
    simp only [iotaBits, hne, ↓reduceIte]
    rfl

-- Helper: `((1 + (modulus - 0)) * fSub a b) % modulus = 0 → a = b`
private theorem transEq_of_flagZero {a b : Nat} (ha : a < modulus) (hb : b < modulus)
    (hc : ((1 + (modulus - 0)) * fSub a b) % modulus = 0) : a = b := by
  have hmod1 : (1 + (modulus - 0)) % modulus = 1 := by unfold modulus; decide
  have hmul : ((1 + (modulus - 0)) * fSub a b) % modulus = fSub a b := by
    rw [Nat.mul_mod, hmod1, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (fSub_lt a b)]
  rw [hmul] at hc
  exact (fSub_eq_zero_iff ha hb).mp hc

-- Theorem 4: Full 24-row Keccak-f[1600] block soundness.
theorem keccakBlock_sound {H : Nat} {t : Trace} (h : KeccakAirSat H t)
    {p : Nat} (hp : numRounds * (p + 1) ≤ H) :
    validLimbState (preLimb t (numRounds * p)) ∧
    (∀ k < numRounds, ∀ i < 100, preLimb t (numRounds * p + k) i = preLimb t (numRounds * p) i) ∧
    (∀ i < 100, outLimb t (numRounds * p + 23) i = keccakFLimbs (preLimb t (numRounds * p)) i) := by
  have hflags := stepFlags_exact h
  have ha0 : ∀ i < 100, aLimb t (numRounds * p) i = preLimb t (numRounds * p) i := by
    intro i hi
    have hr : numRounds * p < H := by unfold numRounds at *; omega
    have h0 := h.firstStepPreimage (numRounds * p) hr i hi
    rw [hflags _ hr 0 (by decide)] at h0
    have hmod : (numRounds * p) % numRounds = 0 := by unfold numRounds; omega
    rw [hmod] at h0
    simp only [↓reduceIte, Nat.one_mul] at h0
    rw [Nat.mod_eq_of_lt (fSub_lt _ _)] at h0
    have h1 : preLimb t (numRounds * p) i < modulus :=
      h.canonical (numRounds * p) hr (preimageBase + i) (by unfold preimageBase numKeccakCols; omega)
    have h2 : aLimb t (numRounds * p) i < modulus :=
      h.canonical (numRounds * p) hr (aBase + i) (by unfold aBase numKeccakCols; omega)
    exact ((fSub_eq_zero_iff h1 h2).mp h0).symm
  have hpre_const : ∀ k < numRounds, ∀ i < 100,
      preLimb t (numRounds * p + k) i = preLimb t (numRounds * p) i := by
    intro k hk
    induction k with
    | zero => intro i _; simp
    | succ k ih =>
      intro i hi
      have htr : numRounds * p + k + 1 < H := by unfold numRounds at *; omega
      have hc := h.transPreimage (numRounds * p + k) htr i hi
      have hflag0 : stepFlag t (numRounds * p + k) 23 = 0 := by
        rw [hflags _ (by omega) 23 (by decide)]
        have hmod : (numRounds * p + k) % numRounds = k := by unfold numRounds at *; omega
        rw [hmod]
        have : 23 ≠ k := by unfold numRounds at *; omega
        simp [this]
      rw [hflag0] at hc
      have h1 : preLimb t (numRounds * p + k) i < modulus :=
        h.canonical (numRounds * p + k) (by omega) (preimageBase + i) (by unfold preimageBase numKeccakCols; omega)
      have h2 : preLimb t (numRounds * p + k + 1) i < modulus :=
        h.canonical (numRounds * p + k + 1) htr (preimageBase + i) (by unfold preimageBase numKeccakCols; omega)
      have heq := transEq_of_flagZero h1 h2 hc
      rw [show numRounds * p + (k + 1) = numRounds * p + k + 1 by omega, ← heq]
      exact ih (by omega) i hi
  have hchain : ∀ k < numRounds, ∀ i < 100,
      aLimb t (numRounds * p + k) i = keccakFRounds k (preLimb t (numRounds * p)) i := by
    intro k hk
    induction k with
    | zero =>
      intro i hi
      simpa [keccakFRounds] using ha0 i hi
    | succ k ih =>
      intro i hi
      have htr : numRounds * p + k + 1 < H := by unfold numRounds at *; omega
      have hrow := (keccakRow_sound h (r := numRounds * p + k) (by omega)).2
      have hmod : (numRounds * p + k) % numRounds = k := by unfold numRounds at *; omega
      have hc := h.transNextA (numRounds * p + k) htr i hi
      have hflag0 : stepFlag t (numRounds * p + k) 23 = 0 := by
        rw [hflags _ (by omega) 23 (by decide), hmod]
        have : 23 ≠ k := by unfold numRounds at *; omega
        simp [this]
      rw [hflag0] at hc
      have h1 : outLimb t (numRounds * p + k) i < modulus := by
        unfold outLimb
        split
        · exact h.canonical _ (by omega) (aPrimePrimePrime00LimbsBase + i) (by unfold aPrimePrimePrime00LimbsBase numKeccakCols; omega)
        · exact h.canonical _ (by omega) (aPrimePrimeBase + i) (by unfold aPrimePrimeBase numKeccakCols; omega)
      have h2 : aLimb t (numRounds * p + k + 1) i < modulus :=
        h.canonical _ htr (aBase + i) (by unfold aBase numKeccakCols; omega)
      have heq := transEq_of_flagZero h1 h2 hc
      rw [show numRounds * p + (k + 1) = numRounds * p + k + 1 by omega, ← heq, hrow i hi, hmod]
      exact keccakRoundLimbs_congr k (ih (by omega)) i hi
  have hpre_valid : validLimbState (preLimb t (numRounds * p)) := by
    intro i hi
    rw [← ha0 i hi]
    exact (keccakRow_sound h (r := numRounds * p) (by unfold numRounds at *; omega)).1 i hi
  refine ⟨hpre_valid, hpre_const, ?_⟩
  intro i hi
  have hrow23 := (keccakRow_sound h (r := numRounds * p + 23) (by unfold numRounds at *; omega)).2 i hi
  have hmod23 : (numRounds * p + 23) % numRounds = 23 := by unfold numRounds; omega
  rw [hrow23, hmod23]
  exact keccakRoundLimbs_congr 23 (hchain 23 (by decide)) i hi

-- Honest Keccak trace witness builder for an arbitrary sequence of block preimages.
def honestKeccakCol (inputs : Nat → LimbState) (r c : Nat) : Nat :=
  let p := r / numRounds
  let k := r % numRounds
  let cur := keccakFRounds k (inputs p)
  let curBits := limbsToBits cur
  if c < numRounds then
    if c = k then 1 else 0
  else if c = exportCol then
    0
  else if c < aBase then
    inputs p (c - preimageBase)
  else if c < cBase then
    cur (c - aBase)
  else if c < cPrimeBase then
    thetaCol curBits ((c - cBase) / 64) ((c - cBase) % 64)
  else if c < aPrimeBase then
    let off := c - cPrimeBase
    let x := off / 64
    let z := off % 64
    bitXor3 (thetaCol curBits x z) (thetaCol curBits ((x + 4) % 5) z)
            (thetaCol curBits ((x + 1) % 5) ((z + 63) % 64))
  else if c < aPrimePrimeBase then
    let off := c - aPrimeBase
    thetaBits curBits ((off / 64) / 5) ((off / 64) % 5) (off % 64)
  else if c < aPrimePrime00BitsBase then
    bitsToLimbs (chiBits (rhoPiBits (thetaBits curBits))) (c - aPrimePrimeBase)
  else if c < aPrimePrimePrime00LimbsBase then
    chiBits (rhoPiBits (thetaBits curBits)) 0 0 (c - aPrimePrime00BitsBase)
  else if c < numKeccakCols then
    keccakRoundLimbs k cur (c - aPrimePrimePrime00LimbsBase)
  else
    0

private theorem honest_stepFlag (inputs : Nat → LimbState) (r i : Nat) (hi : i < numRounds) :
    stepFlag (honestKeccakCol inputs) r i = if i = r % numRounds then 1 else 0 := by
  unfold stepFlag honestKeccakCol stepFlagsBase; simp [hi]

private theorem honest_export (inputs : Nat → LimbState) (r : Nat) :
    exportFlag (honestKeccakCol inputs) r = 0 := by
  unfold exportFlag honestKeccakCol exportCol numRounds; simp

private theorem honest_preLimb (inputs : Nat → LimbState) (r i : Nat) (hi : i < 100) :
    preLimb (honestKeccakCol inputs) r i = inputs (r / numRounds) i := by
  unfold preLimb honestKeccakCol preimageBase aBase exportCol numRounds
  simp only [show ¬(25 + i < 24) by omega, show ¬(25 + i = 24) by omega,
             show 25 + i < 125 by omega, ↓reduceIte, show 25 + i - 25 = i by omega]

private theorem honest_aLimb (inputs : Nat → LimbState) (r i : Nat) (hi : i < 100) :
    aLimb (honestKeccakCol inputs) r i = keccakFRounds (r % numRounds) (inputs (r / numRounds)) i := by
  unfold aLimb honestKeccakCol aBase cBase exportCol numRounds
  simp only [show ¬(125 + i < 24) by omega, show ¬(125 + i = 24) by omega,
             show ¬(125 + i < 125) by omega, show 125 + i < 225 by omega,
             ↓reduceIte, show 125 + i - 125 = i by omega]

private theorem honest_cBit (inputs : Nat → LimbState) (r x z : Nat) (hx : x < 5) (hz : z < 64) :
    cBit (honestKeccakCol inputs) r x z =
      thetaCol (limbsToBits (keccakFRounds (r % numRounds) (inputs (r / numRounds)))) x z := by
  unfold cBit honestKeccakCol cBase cPrimeBase aBase exportCol numRounds
  simp only [show ¬(225 + 64 * x + z < 24) by omega, show ¬(225 + 64 * x + z = 24) by omega,
             show ¬(225 + 64 * x + z < 125) by omega, show ¬(225 + 64 * x + z < 225) by omega,
             show 225 + 64 * x + z < 545 by omega, ↓reduceIte]
  rw [show (225 + 64 * x + z - 225) / 64 = x by omega, show (225 + 64 * x + z - 225) % 64 = z by omega]

private theorem honest_cPrimeBit (inputs : Nat → LimbState) (r x z : Nat) (hx : x < 5) (hz : z < 64) :
    cPrimeBit (honestKeccakCol inputs) r x z =
      let bs := limbsToBits (keccakFRounds (r % numRounds) (inputs (r / numRounds)))
      bitXor3 (thetaCol bs x z) (thetaCol bs ((x + 4) % 5) z) (thetaCol bs ((x + 1) % 5) ((z + 63) % 64)) := by
  unfold cPrimeBit honestKeccakCol cPrimeBase aPrimeBase cBase aBase exportCol numRounds
  simp only [show ¬(545 + 64 * x + z < 24) by omega, show ¬(545 + 64 * x + z = 24) by omega,
             show ¬(545 + 64 * x + z < 125) by omega, show ¬(545 + 64 * x + z < 225) by omega,
             show ¬(545 + 64 * x + z < 545) by omega, show 545 + 64 * x + z < 865 by omega, ↓reduceIte]
  rw [show (545 + 64 * x + z - 545) / 64 = x by omega, show (545 + 64 * x + z - 545) % 64 = z by omega]

private theorem honest_aPrimeBit (inputs : Nat → LimbState) (r y x z : Nat)
    (hy : y < 5) (hx : x < 5) (hz : z < 64) :
    aPrimeBit (honestKeccakCol inputs) r y x z =
      thetaBits (limbsToBits (keccakFRounds (r % numRounds) (inputs (r / numRounds)))) y x z := by
  unfold aPrimeBit honestKeccakCol aPrimeBase aPrimePrimeBase cPrimeBase cBase aBase exportCol numRounds
  simp only [show ¬(865 + 64 * (5 * y + x) + z < 24) by omega, show ¬(865 + 64 * (5 * y + x) + z = 24) by omega,
             show ¬(865 + 64 * (5 * y + x) + z < 125) by omega, show ¬(865 + 64 * (5 * y + x) + z < 225) by omega,
             show ¬(865 + 64 * (5 * y + x) + z < 545) by omega, show ¬(865 + 64 * (5 * y + x) + z < 865) by omega,
             show 865 + 64 * (5 * y + x) + z < 2465 by omega, ↓reduceIte]
  rw [show (865 + 64 * (5 * y + x) + z - 865) / 64 / 5 = y by omega,
      show (865 + 64 * (5 * y + x) + z - 865) / 64 % 5 = x by omega,
      show (865 + 64 * (5 * y + x) + z - 865) % 64 = z by omega]

private theorem honest_aPPLimb (inputs : Nat → LimbState) (r i : Nat) (hi : i < 100) :
    aPPLimb (honestKeccakCol inputs) r i =
      bitsToLimbs (chiBits (rhoPiBits (thetaBits (limbsToBits (keccakFRounds (r % numRounds) (inputs (r / numRounds))))))) i := by
  unfold aPPLimb honestKeccakCol aPrimePrimeBase aPrimePrime00BitsBase aPrimeBase cPrimeBase cBase aBase exportCol numRounds
  simp only [show ¬(2465 + i < 24) by omega, show ¬(2465 + i = 24) by omega,
             show ¬(2465 + i < 125) by omega, show ¬(2465 + i < 225) by omega,
             show ¬(2465 + i < 545) by omega, show ¬(2465 + i < 865) by omega,
             show ¬(2465 + i < 2465) by omega, show 2465 + i < 2565 by omega,
             ↓reduceIte, show 2465 + i - 2465 = i by omega]

private theorem honest_aPP00Bit (inputs : Nat → LimbState) (r z : Nat) (hz : z < 64) :
    aPP00Bit (honestKeccakCol inputs) r z =
      chiBits (rhoPiBits (thetaBits (limbsToBits (keccakFRounds (r % numRounds) (inputs (r / numRounds)))))) 0 0 z := by
  unfold aPP00Bit honestKeccakCol aPrimePrime00BitsBase aPrimePrimePrime00LimbsBase aPrimePrimeBase aPrimeBase cPrimeBase cBase aBase exportCol numRounds
  simp only [show ¬(2565 + z < 24) by omega, show ¬(2565 + z = 24) by omega,
             show ¬(2565 + z < 125) by omega, show ¬(2565 + z < 225) by omega,
             show ¬(2565 + z < 545) by omega, show ¬(2565 + z < 865) by omega,
             show ¬(2565 + z < 2465) by omega, show ¬(2565 + z < 2565) by omega,
             show 2565 + z < 2629 by omega, ↓reduceIte, show 2565 + z - 2565 = z by omega]

private theorem honest_outLimb (inputs : Nat → LimbState) (r i : Nat) (hi : i < 100) :
    outLimb (honestKeccakCol inputs) r i =
      keccakRoundLimbs (r % numRounds) (keccakFRounds (r % numRounds) (inputs (r / numRounds))) i := by
  unfold outLimb
  by_cases hi4 : i < 4
  · simp only [hi4, ↓reduceIte]
    unfold honestKeccakCol aPrimePrimePrime00LimbsBase numKeccakCols aPrimePrime00BitsBase aPrimePrimeBase aPrimeBase cPrimeBase cBase aBase exportCol numRounds
    simp only [show ¬(2629 + i < 24) by omega, show ¬(2629 + i = 24) by omega,
               show ¬(2629 + i < 125) by omega, show ¬(2629 + i < 225) by omega,
               show ¬(2629 + i < 545) by omega, show ¬(2629 + i < 865) by omega,
               show ¬(2629 + i < 2465) by omega, show ¬(2629 + i < 2565) by omega,
               show ¬(2629 + i < 2629) by omega, show 2629 + i < 2633 by omega,
               ↓reduceIte, show 2629 + i - 2629 = i by omega]
  · simp only [hi4, ↓reduceIte]
    change aPPLimb (honestKeccakCol inputs) r i = _
    rw [honest_aPPLimb inputs r i hi]
    unfold keccakRoundLimbs keccakRoundBits bitsToLimbs packLimb
    apply packBits_congr
    intro k _
    have hne : ¬((i / 4) / 5 = 0 ∧ (i / 4) % 5 = 0) := by omega
    simp only [iotaBits, hne, ↓reduceIte]

private theorem honest_canonical {inputs : Nat → LimbState}
    (hvalid : ∀ p, validLimbState (inputs p)) (r c : Nat) (hc : c < numKeccakCols) :
    honestKeccakCol inputs r c < modulus := by
  let cur := keccakFRounds (r % numRounds) (inputs (r / numRounds))
  have hcur_valid : ∀ p k, validLimbState (keccakFRounds k (inputs p)) := by
    intro p k; cases k with | zero => exact hvalid p | succ k => exact keccakRoundLimbs_valid k _
  by_cases h1 : c < numRounds
  · have := honest_stepFlag inputs r c h1
    unfold stepFlag stepFlagsBase at this; simp only [Nat.zero_add] at this
    rw [this]; split <;> (unfold modulus; decide)
  by_cases h2 : c = exportCol
  · rw [h2]; have := honest_export inputs r; unfold exportFlag at this; rw [this]; unfold modulus; decide
  by_cases h3 : c < aBase
  · have hi : c - preimageBase < 100 := by unfold preimageBase aBase exportCol numRounds at *; omega
    have hsub : preimageBase + (c - preimageBase) = c := by unfold preimageBase exportCol numRounds at *; omega
    have := honest_preLimb inputs r (c - preimageBase) hi
    unfold preLimb at this; rw [hsub] at this; rw [this]
    have := hvalid (r / numRounds) (c - preimageBase) hi; unfold modulus; omega
  by_cases h4 : c < cBase
  · have hi : c - aBase < 100 := by unfold aBase cBase at *; omega
    have hsub : aBase + (c - aBase) = c := by omega
    have := honest_aLimb inputs r (c - aBase) hi
    unfold aLimb at this; rw [hsub] at this; rw [this]
    have := hcur_valid (r / numRounds) (r % numRounds) (c - aBase) hi; unfold modulus; omega
  by_cases h5 : c < cPrimeBase
  · let x := (c - cBase) / 64; let z := (c - cBase) % 64
    have hx : x < 5 := by unfold x cBase cPrimeBase at *; omega
    have hz : z < 64 := Nat.mod_lt _ (by decide)
    have hsub : cBase + 64 * x + z = c := by unfold x z; omega
    have := honest_cBit inputs r x z hx hz
    unfold cBit at this; rw [hsub] at this; rw [this]
    exact Nat.lt_of_le_of_lt (thetaCol_le_one (limbsToBits_valid cur) hx hz) (by unfold modulus; decide)
  by_cases h6 : c < aPrimeBase
  · let x := (c - cPrimeBase) / 64; let z := (c - cPrimeBase) % 64
    have hx : x < 5 := by unfold x cPrimeBase aPrimeBase at *; omega
    have hz : z < 64 := Nat.mod_lt _ (by decide)
    have hsub : cPrimeBase + 64 * x + z = c := by unfold x z; omega
    have := honest_cPrimeBit inputs r x z hx hz
    unfold cPrimeBit at this; rw [hsub] at this; rw [this]
    exact Nat.lt_of_le_of_lt (bitXor3_le_one (thetaCol_le_one (limbsToBits_valid cur) hx hz)
      (thetaCol_le_one (limbsToBits_valid cur) (Nat.mod_lt _ (by decide)) hz)
      (thetaCol_le_one (limbsToBits_valid cur) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))))
      (by unfold modulus; decide)
  by_cases h7 : c < aPrimePrimeBase
  · let lane := (c - aPrimeBase) / 64; let y := lane / 5; let x := lane % 5; let z := (c - aPrimeBase) % 64
    have hy : y < 5 := by unfold y lane aPrimeBase aPrimePrimeBase at *; omega
    have hx : x < 5 := Nat.mod_lt _ (by decide)
    have hz : z < 64 := Nat.mod_lt _ (by decide)
    have hsub : aPrimeBase + 64 * (5 * y + x) + z = c := by unfold y x lane z; omega
    have := honest_aPrimeBit inputs r y x z hy hx hz
    unfold aPrimeBit at this; rw [hsub] at this; rw [this]
    exact Nat.lt_of_le_of_lt (thetaBits_valid (limbsToBits_valid cur) y hy x hx z hz) (by unfold modulus; decide)
  by_cases h8 : c < aPrimePrime00BitsBase
  · have hi : c - aPrimePrimeBase < 100 := by unfold aPrimePrimeBase aPrimePrime00BitsBase at *; omega
    have hsub : aPrimePrimeBase + (c - aPrimePrimeBase) = c := by omega
    have := honest_aPPLimb inputs r (c - aPrimePrimeBase) hi
    unfold aPPLimb at this; rw [hsub] at this; rw [this]
    exact Nat.lt_trans (bitsToLimbs_valid (chiBits_valid (rhoPiBits_valid (thetaBits_valid (limbsToBits_valid cur))))
      (c - aPrimePrimeBase) hi) (by unfold modulus; decide)
  by_cases h9 : c < aPrimePrimePrime00LimbsBase
  · have hz : c - aPrimePrime00BitsBase < 64 := by unfold aPrimePrime00BitsBase aPrimePrimePrime00LimbsBase at *; omega
    have hsub : aPrimePrime00BitsBase + (c - aPrimePrime00BitsBase) = c := by omega
    have := honest_aPP00Bit inputs r (c - aPrimePrime00BitsBase) hz
    unfold aPP00Bit at this; rw [hsub] at this; rw [this]
    exact Nat.lt_of_le_of_lt (chiBits_valid (rhoPiBits_valid (thetaBits_valid (limbsToBits_valid cur))) 0 (by decide) 0 (by decide) _ hz)
      (by unfold modulus; decide)
  · have hi : c - aPrimePrimePrime00LimbsBase < 4 := by unfold aPrimePrimePrime00LimbsBase numKeccakCols at *; omega
    have hsub : aPrimePrimePrime00LimbsBase + (c - aPrimePrimePrime00LimbsBase) = c := by omega
    have := honest_outLimb inputs r (c - aPrimePrimePrime00LimbsBase) (by omega)
    unfold outLimb at this; simp only [hi, ↓reduceIte] at this; rw [hsub] at this; rw [this]
    exact Nat.lt_trans (keccakRoundLimbs_valid (r % numRounds) cur (c - aPrimePrimePrime00LimbsBase) (by omega))
      (by unfold modulus; decide)

private theorem thetaParity_for_state {bs : BitState} (hbs : validBitState bs) {x z : Nat}
    (hx : x < 5) (hz : z < 64) :
    thetaParityCubic (thetaBits bs 0 x z) (thetaBits bs 1 x z) (thetaBits bs 2 x z)
      (thetaBits bs 3 x z) (thetaBits bs 4 x z)
      (bitXor3 (thetaCol bs x z) (thetaCol bs ((x + 4) % 5) z) (thetaCol bs ((x + 1) % 5) ((z + 63) % 64))) = 0 := by
  have hcp_is : bitXor3 (thetaCol bs x z) (thetaCol bs ((x + 4) % 5) z) (thetaCol bs ((x + 1) % 5) ((z + 63) % 64)) =
      bitXor5 (thetaBits bs 0 x z) (thetaBits bs 1 x z) (thetaBits bs 2 x z)
              (thetaBits bs 3 x z) (thetaBits bs 4 x z) := by
    unfold thetaBits
    rw [bitXor5_shift (hbs 0 (by decide) x hx z hz) (hbs 1 (by decide) x hx z hz)
          (hbs 2 (by decide) x hx z hz) (hbs 3 (by decide) x hx z hz)
          (hbs 4 (by decide) x hx z hz) (thetaD_le_one hbs hz)]
    unfold bitXor3 thetaD
    change bitXor (bitXor (thetaCol bs x z) (thetaCol bs ((x + 4) % 5) z))
                  (thetaCol bs ((x + 1) % 5) ((z + 63) % 64)) =
           bitXor (thetaCol bs x z)
                  (bitXor (thetaCol bs ((x + 4) % 5) z) (thetaCol bs ((x + 1) % 5) ((z + 63) % 64)))
    exact bitXor_assoc (thetaCol_le_one hbs hx hz)
      (thetaCol_le_one hbs (Nat.mod_lt _ (by decide)) hz)
      (thetaCol_le_one hbs (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
  rw [hcp_is]
  exact thetaParity_complete
    (thetaBits_valid hbs 0 (by decide) x hx z hz)
    (thetaBits_valid hbs 1 (by decide) x hx z hz)
    (thetaBits_valid hbs 2 (by decide) x hx z hz)
    (thetaBits_valid hbs 3 (by decide) x hx z hz)
    (thetaBits_valid hbs 4 (by decide) x hx z hz)

-- Completeness theorem: any sequence of valid 16-bit limb preimages produces a full-height
-- trace satisfying EVERY constraint of `KeccakAirSat H`, including filler & tail rows!
theorem honestKeccak_sat {H : Nat} {inputs : Nat → LimbState}
    (hvalid : ∀ p, validLimbState (inputs p)) :
    KeccakAirSat H (honestKeccakCol inputs) := by
  have hcur_valid : ∀ p k, validLimbState (keccakFRounds k (inputs p)) := by
    intro p k; cases k with | zero => exact hvalid p | succ k => exact keccakRoundLimbs_valid k _
  refine ⟨fun r _ c hc => honest_canonical hvalid r c hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; rw [honest_stepFlag inputs 0 0 (by decide)]; rfl
  · intro _ i h1 hi; rw [honest_stepFlag inputs 0 i hi]; simp [show i ≠ 0 by omega]
  · intro r _ i hi
    rw [honest_stepFlag inputs (r + 1) ((i + 1) % numRounds) (Nat.mod_lt _ (by decide)),
        honest_stepFlag inputs r i hi]
    have hiff : (i + 1) % numRounds = (r + 1) % numRounds ↔ i = r % numRounds := by
      unfold numRounds at *; omega
    by_cases heq : i = r % numRounds
    · rw [if_pos (hiff.mpr heq), if_pos heq]
    · rw [if_neg (fun hc => heq (hiff.mp hc)), if_neg heq]
  · intro r _; rw [honest_export inputs r]; exact isBit_zero
  · intro r _; rw [honest_export inputs r]; simp
  · intro r _ i hi
    rw [honest_stepFlag inputs r 0 (by decide), honest_preLimb inputs r i hi, honest_aLimb inputs r i hi]
    by_cases h0 : 0 = r % numRounds
    · rw [← h0]; simp only [↓reduceIte, keccakFRounds, Nat.one_mul]
      have hlt : inputs (r / numRounds) i < modulus := by have := hvalid (r / numRounds) i hi; unfold modulus; omega
      rw [(fSub_eq_zero_iff hlt hlt).mpr rfl]; decide
    · simp [h0]
  · intro r _ i hi
    rw [honest_stepFlag inputs r 23 (by decide), honest_preLimb inputs r i hi, honest_preLimb inputs (r + 1) i hi]
    by_cases h23 : 23 = r % numRounds
    · simp [h23, modulus]
    · have hdiv : (r + 1) / numRounds = r / numRounds := by unfold numRounds at *; omega
      rw [hdiv]
      have hlt : inputs (r / numRounds) i < modulus := by have := hvalid (r / numRounds) i hi; unfold modulus; omega
      rw [(fSub_eq_zero_iff hlt hlt).mpr rfl, Nat.mul_zero, Nat.zero_mod]
  · intro r _ i hi
    rw [honest_stepFlag inputs r 23 (by decide), honest_outLimb inputs r i hi, honest_aLimb inputs (r + 1) i hi]
    by_cases h23 : 23 = r % numRounds
    · simp [h23, modulus]
    · have hdiv : (r + 1) / numRounds = r / numRounds := by unfold numRounds at *; omega
      have hmod : (r + 1) % numRounds = r % numRounds + 1 := by unfold numRounds at *; omega
      rw [hdiv, hmod]
      have hlt : keccakRoundLimbs (r % numRounds) (keccakFRounds (r % numRounds) (inputs (r / numRounds))) i < modulus := by
        have := keccakRoundLimbs_valid (r % numRounds) (keccakFRounds (r % numRounds) (inputs (r / numRounds))) i hi
        unfold modulus; omega
      change ((1 + (modulus - (if 23 = r % numRounds then 1 else 0))) *
        fSub (keccakRoundLimbs (r % numRounds) (keccakFRounds (r % numRounds) (inputs (r / numRounds))) i)
             (keccakRoundLimbs (r % numRounds) (keccakFRounds (r % numRounds) (inputs (r / numRounds))) i)) % modulus = 0
      rw [(fSub_eq_zero_iff hlt hlt).mpr rfl, Nat.mul_zero, Nat.zero_mod]
  · intro r _ x hx z hz
    rw [honest_cBit inputs r x z hx hz]
    have hle := thetaCol_le_one (limbsToBits_valid (keccakFRounds (r % numRounds) (inputs (r / numRounds)))) hx hz
    rcases (show thetaCol (limbsToBits (keccakFRounds (r % numRounds) (inputs (r / numRounds)))) x z = 0 ∨
                 thetaCol (limbsToBits (keccakFRounds (r % numRounds) (inputs (r / numRounds)))) x z = 1 by omega) with e | e
    · rw [e]; exact isBit_zero
    · rw [e]; exact isBit_one
  · intro r _ x hx z hz
    rw [honest_cPrimeBit inputs r x z hx hz, honest_cBit inputs r x z hx hz,
        honest_cBit inputs r _ z (Nat.mod_lt _ (by decide)) hz,
        honest_cBit inputs r _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  · intro r _ y hy x hx z hz
    rw [honest_aPrimeBit inputs r y x z hy hx hz]
    have hle := thetaBits_valid (limbsToBits_valid (keccakFRounds (r % numRounds) (inputs (r / numRounds)))) y hy x hx z hz
    rcases (show thetaBits (limbsToBits (keccakFRounds (r % numRounds) (inputs (r / numRounds)))) y x z = 0 ∨
                 thetaBits (limbsToBits (keccakFRounds (r % numRounds) (inputs (r / numRounds)))) y x z = 1 by omega) with e | e
    · rw [e]; exact isBit_zero
    · rw [e]; exact isBit_one
  · intro r _ y hy x hx l hl
    have hidx : limbIdx y x l < 100 := by unfold limbIdx; omega
    rw [honest_aLimb inputs r (limbIdx y x l) hidx]
    apply congrArg (· % modulus)
    let cur := keccakFRounds (r % numRounds) (inputs (r / numRounds))
    change cur (limbIdx y x l) = _
    have hpack : cur (limbIdx y x l) = packLimb (fun k => limbsToBits cur y x (16 * l + k)) := by
      have hbl : cur (limbIdx y x l) = bitsToLimbs (limbsToBits cur) (limbIdx y x l) :=
        (bitsToLimbs_limbsToBits (hcur_valid (r / numRounds) (r % numRounds)) hidx).symm
      rw [hbl]
      unfold bitsToLimbs packLimb limbIdx
      apply packBits_congr
      intro k _
      rw [show (4 * (5 * y + x) + l) / 4 / 5 = y by omega,
          show (4 * (5 * y + x) + l) / 4 % 5 = x by omega,
          show (4 * (5 * y + x) + l) % 4 * 16 + k = 16 * l + k by omega]
    rw [hpack]
    unfold packLimb
    apply packBits_congr
    intro k hk
    have hz : 16 * l + k < 64 := by omega
    rw [honest_aPrimeBit inputs r y x _ hy hx hz, honest_cBit inputs r x _ hx hz, honest_cPrimeBit inputs r x _ hx hz]
    dsimp only []
    have h1 := thetaCol_le_one (limbsToBits_valid cur) hx hz
    have h2 := thetaCol_le_one (limbsToBits_valid cur) (x := (x + 4) % 5) (Nat.mod_lt _ (by decide)) hz
    have h3 := thetaCol_le_one (limbsToBits_valid cur) (x := (x + 1) % 5) (Nat.mod_lt _ (by decide)) (z := (16 * l + k + 63) % 64) (Nat.mod_lt _ (by decide))
    have h4 := limbsToBits_valid cur y hy x hx _ hz
    have hcc : bitXor (thetaCol (limbsToBits cur) x (16 * l + k))
        (bitXor3 (thetaCol (limbsToBits cur) x (16 * l + k))
                 (thetaCol (limbsToBits cur) ((x + 4) % 5) (16 * l + k))
                 (thetaCol (limbsToBits cur) ((x + 1) % 5) ((16 * l + k + 63) % 64))) =
        thetaD (limbsToBits cur) x (16 * l + k) := by
      unfold bitXor3 thetaD
      rw [bitXor_assoc h1 h2 h3, bitXor_cancel_left h1 (bitXor_le_one h2 h3)]
    change limbsToBits cur y x (16 * l + k) =
      bitXor (thetaBits (limbsToBits cur) y x (16 * l + k))
        (bitXor (thetaCol (limbsToBits cur) x (16 * l + k))
          (bitXor3 (thetaCol (limbsToBits cur) x (16 * l + k))
                   (thetaCol (limbsToBits cur) ((x + 4) % 5) (16 * l + k))
                   (thetaCol (limbsToBits cur) ((x + 1) % 5) ((16 * l + k + 63) % 64))))
    rw [hcc]
    unfold thetaBits
    exact (bitXor_cancel_right h4 (bitXor_le_one h2 h3)).symm
  · intro r _ x hx z hz
    rw [honest_aPrimeBit inputs r 0 x z (by decide) hx hz, honest_aPrimeBit inputs r 1 x z (by decide) hx hz,
        honest_aPrimeBit inputs r 2 x z (by decide) hx hz, honest_aPrimeBit inputs r 3 x z (by decide) hx hz,
        honest_aPrimeBit inputs r 4 x z (by decide) hx hz, honest_cPrimeBit inputs r x z hx hz]
    exact thetaParity_for_state (limbsToBits_valid (keccakFRounds (r % numRounds) (inputs (r / numRounds)))) hx hz
  · intro r _ y hy x hx l hl
    rw [honest_aPPLimb inputs r (limbIdx y x l) (by unfold limbIdx; omega)]
    apply congrArg (· % modulus)
    unfold bitsToLimbs packLimb limbIdx
    apply packBits_congr
    intro k hk
    rw [show (4 * (5 * y + x) + l) / 4 / 5 = y by omega,
        show (4 * (5 * y + x) + l) / 4 % 5 = x by omega,
        show (4 * (5 * y + x) + l) % 4 * 16 + k = 16 * l + k by omega]
    unfold chiBits rhoPiBits
    dsimp only []
    have h1 := honest_aPrimeBit inputs r ((x + 1) % 5)
      (((x + 1) % 5 + 3 * y) % 5)
      ((16 * l + k + 64 - keccakRot (((x + 1) % 5 + 3 * y) % 5) ((x + 1) % 5)) % 64)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    have h2 := honest_aPrimeBit inputs r ((x + 2) % 5)
      (((x + 2) % 5 + 3 * y) % 5)
      ((16 * l + k + 64 - keccakRot (((x + 2) % 5 + 3 * y) % 5) ((x + 2) % 5)) % 64)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    have h3 := honest_aPrimeBit inputs r x
      ((x + 3 * y) % 5)
      ((16 * l + k + 64 - keccakRot ((x + 3 * y) % 5) x) % 64)
      hx (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    rw [h1, h2, h3]
  · intro r _ z hz
    rw [honest_aPP00Bit inputs r z hz]
    have hle := chiBits_valid (rhoPiBits_valid (thetaBits_valid (limbsToBits_valid
      (keccakFRounds (r % numRounds) (inputs (r / numRounds)))))) 0 (by decide) 0 (by decide) z hz
    rcases (show chiBits (rhoPiBits (thetaBits (limbsToBits (keccakFRounds (r % numRounds) (inputs (r / numRounds)))))) 0 0 z = 0 ∨
                 chiBits (rhoPiBits (thetaBits (limbsToBits (keccakFRounds (r % numRounds) (inputs (r / numRounds)))))) 0 0 z = 1 by omega) with e | e
    · rw [e]; exact isBit_zero
    · rw [e]; exact isBit_one
  · intro r _ l hl
    rw [honest_aPPLimb inputs r (limbIdx 0 0 l) (by unfold limbIdx; omega)]
    apply congrArg (· % modulus)
    unfold bitsToLimbs packLimb limbIdx
    apply packBits_congr
    intro k hk
    rw [show (4 * (5 * 0 + 0) + l) / 4 / 5 = 0 by omega,
        show (4 * (5 * 0 + 0) + l) / 4 % 5 = 0 by omega,
        show (4 * (5 * 0 + 0) + l) % 4 * 16 + k = 16 * l + k by omega,
        honest_aPP00Bit inputs r (16 * l + k) (by omega)]
  · intro r _ l hl
    rw [honest_outLimb inputs r l (by omega)]
    apply congrArg (· % modulus)
    unfold keccakRoundLimbs keccakRoundBits bitsToLimbs packLimb
    apply packBits_congr
    intro k hk
    rw [show l / 4 / 5 = 0 by omega, show l / 4 % 5 = 0 by omega,
        show l % 4 * 16 + k = 16 * l + k by omega]
    simp only [iotaBits, and_self, ↓reduceIte]
    rw [rcFlagSum_at_round (Nat.mod_lt _ (by decide)) (fun j hj => honest_stepFlag inputs r j hj),
        honest_aPP00Bit inputs r (16 * l + k) (by omega)]

end Ghost.Circuits

#print axioms Ghost.Circuits.stepFlags_exact
#print axioms Ghost.Circuits.keccakRow_theta_sound
#print axioms Ghost.Circuits.keccakRow_sound
#print axioms Ghost.Circuits.keccakBlock_sound
#print axioms Ghost.Circuits.honestKeccak_sat
