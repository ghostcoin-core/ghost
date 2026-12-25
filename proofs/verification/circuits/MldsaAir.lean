/- Formalization and soundness/completeness proofs for the ML-DSA-44 (FIPS 204)
   verification circuit tables over BabyBear (`proofs/src/mldsa/{tables.rs,chunk.rs}`):
   - `MlTable::Z` infinity-norm bound `‖z‖_∞ < γ₁ - β`
   - `MlTable::Butterfly` integer-exact NTT butterfly mod `q`
   - `MlTable::Mac` integer-exact base-`2^12` NTT identity `∑ A_s z_s - c t ≡ w (mod q)`
   - `MlTable::Expand` rejection sampling exactness `cand < q`
   - `MlTable::T1` 10-bit unpacking × `2^13`
   - `MlTable::Hint` `UseHint` decomposition/range and 7-bit `∑ h ≤ ω = 80` budget check
   - Combined `mldsa_slot_sound` linking `tr = SHAKE256(pk, 64)` (`key_id`),
     `μ = SHAKE256(tr || 0 || 11 || "ghost/tx/v1" || msg, 64)`, and `c̃' = c̃`. -/
import FieldArith

namespace Ghost.Circuits

-- Exact FIPS 204 ML-DSA-44 constants & exported table geometry.
theorem mldsa_geometry_exact :
    mldsaQ = 8380417 ∧
    mldsaQ = 2 ^ 23 - 2 ^ 13 + 1 ∧
    mldsaQ = 1 + 2046 * 4096 ∧
    mldsaN = 256 ∧
    mldsaK = 4 ∧
    mldsaL = 4 ∧
    mldsaTau = 39 ∧
    mldsaBeta = 78 ∧
    mldsaGamma1 = 131072 ∧
    mldsaGamma2 = 95232 ∧
    mldsaOmega = 80 ∧
    mldsaD = 13 ∧
    mldsaZShift = mldsaGamma1 - mldsaBeta - 1 ∧
    mldsaZSpan = 2 * mldsaZShift ∧
    mldsaTxContext = [103, 104, 111, 115, 116, 47, 116, 120, 47, 118, 49] ∧
    mldsaTxContext.length = 11 ∧
    mldsaTable_z_mainWidth = 36 ∧ mldsaTable_z_constraints = 37 ∧
    mldsaTable_butterfly_mainWidth = 81 ∧ mldsaTable_butterfly_constraints = 82 ∧
    mldsaTable_mac_mainWidth = 323 ∧ mldsaTable_mac_constraints = 326 ∧
    mldsaTable_expand_mainWidth = 314 ∧ mldsaTable_expand_constraints = 332 ∧
    mldsaTable_hint_mainWidth = 656 ∧ mldsaTable_hint_constraints = 704 ∧
    mldsaTable_t1_mainWidth = 320 ∧ mldsaTable_t1_constraints = 320 := by
  decide

-- Integer modular equality helper over `Int` with `modulus` (BabyBear).
private theorem int_eq_of_mod_babybear {a b : Int}
    (ha : -(modulus : Int) / 2 < a ∧ a < (modulus : Int) / 2)
    (hb : -(modulus : Int) / 2 < b ∧ b < (modulus : Int) / 2)
    (hmod : (a - b) % (modulus : Int) = 0) :
    a = b := by
  have hm : (modulus : Int) = 2013265921 := by unfold modulus; rfl
  rw [hm] at ha hb hmod
  omega

-- =============================================================================
-- 1. MlTable::Z — Infinity-norm bound `‖z‖_∞ < γ₁ - β` (`tables.rs` lines 1472-1479)
-- =============================================================================

structure ZRowSat (bits : Nat → Nat) : Prop where
  bools : ∀ i < 36, bits i = 0 ∨ bits i = 1
  spanEq : (packBits bits 18 + packBits (fun i => bits (18 + i)) 18) % modulus = mldsaZSpan % modulus

theorem z_norm_sound {bits : Nat → Nat} (h : ZRowSat bits) :
    let u := packBits bits 18
    let zSigned : Int := (u : Int) - (mldsaZShift : Int)
    let zWire : Nat := (u + (mldsaQ - mldsaZShift)) % mldsaQ
    u ≤ mldsaZSpan ∧
    -((mldsaGamma1 - mldsaBeta : Nat) : Int) < zSigned ∧
    zSigned < ((mldsaGamma1 - mldsaBeta : Nat) : Int) ∧
    (zSigned - (zWire : Int)) % (mldsaQ : Int) = 0 := by
  have hu_lt : packBits bits 18 < 2 ^ 18 :=
    packBits_lt (fun i hi => by rcases h.bools i (by omega) with h0 | h1 <;> omega)
  have hv_lt : packBits (fun i => bits (18 + i)) 18 < 2 ^ 18 :=
    packBits_lt (fun i hi => by rcases h.bools (18 + i) (by omega) with h0 | h1 <;> omega)
  have hsum_eq : packBits bits 18 + packBits (fun i => bits (18 + i)) 18 = mldsaZSpan := by
    have he := h.spanEq
    unfold modulus mldsaZSpan at he
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)] at he
    exact he
  have hu_le : packBits bits 18 ≤ mldsaZSpan := by omega
  refine ⟨hu_le, ?_, ?_, ?_⟩
  · unfold mldsaGamma1 mldsaBeta mldsaZShift; omega
  · unfold mldsaZSpan at hu_le; unfold mldsaGamma1 mldsaBeta mldsaZShift; omega
  · unfold mldsaZSpan at hu_le; unfold mldsaQ mldsaZShift
    by_cases hlt : packBits bits 18 < 130993
    · have hmod : (packBits bits 18 + (8380417 - 130993)) % 8380417 = packBits bits 18 + 8249424 := by
        rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hmod : (packBits bits 18 + (8380417 - 130993)) % 8380417 = packBits bits 18 - 130993 := by
        have h1 : packBits bits 18 + (8380417 - 130993) = (packBits bits 18 - 130993) + 8380417 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega

theorem z_norm_complete (zSigned : Int)
    (hlo : -((mldsaGamma1 - mldsaBeta : Nat) : Int) < zSigned)
    (hhi : zSigned < ((mldsaGamma1 - mldsaBeta : Nat) : Int)) :
    let u : Nat := Int.toNat (zSigned + (mldsaZShift : Int))
    let v : Nat := mldsaZSpan - u
    let bits : Nat → Nat := fun i => if i < 18 then (u / 2 ^ i) % 2 else (v / 2 ^ (i - 18)) % 2
    ZRowSat bits ∧
    (packBits bits 18 : Int) - (mldsaZShift : Int) = zSigned := by
  have hlo' : -130994 < zSigned := by simpa [mldsaGamma1, mldsaBeta] using hlo
  have hhi' : zSigned < 130994 := by simpa [mldsaGamma1, mldsaBeta] using hhi
  have hu_le : Int.toNat (zSigned + (mldsaZShift : Int)) ≤ mldsaZSpan := by
    unfold mldsaZShift mldsaZSpan; omega
  have hu_lt : Int.toNat (zSigned + (mldsaZShift : Int)) < 2 ^ 18 := by
    unfold mldsaZSpan at hu_le; omega
  have hv_lt : mldsaZSpan - Int.toNat (zSigned + (mldsaZShift : Int)) < 2 ^ 18 := by
    unfold mldsaZSpan; omega
  let u : Nat := Int.toNat (zSigned + (mldsaZShift : Int))
  let v : Nat := mldsaZSpan - u
  let bits : Nat → Nat := fun i => if i < 18 then (u / 2 ^ i) % 2 else (v / 2 ^ (i - 18)) % 2
  have hpu : packBits bits 18 = u := by
    rw [show packBits bits 18 = packBits (fun i => (u / 2 ^ i) % 2) 18 from
      packBits_congr (fun i hi => by simp [bits, hi])]
    exact packBits_extract_bit hu_lt
  have hpv : packBits (fun i => bits (18 + i)) 18 = v := by
    rw [show packBits (fun i => bits (18 + i)) 18 = packBits (fun i => (v / 2 ^ i) % 2) 18 from
      packBits_congr (fun i _ => by dsimp only [bits]; rw [if_neg (by omega)]; simp)]
    exact packBits_extract_bit hv_lt
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i _
    dsimp only [bits]
    split <;> omega
  · rw [hpu, hpv]
    have : u + v = mldsaZSpan := by omega
    rw [this]
  · rw [hpu]
    dsimp only [u]; unfold mldsaZShift; omega

-- =============================================================================
-- 2. MlTable::Butterfly — Integer-exact NTT butterfly mod `q` (`tables.rs` lines 1294-1312)
-- =============================================================================

def butterflyTwiddleSum (zeta : Nat) (bBits : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => butterflyTwiddleSum zeta bBits j + ((2 ^ j * zeta) % mldsaQ) * bBits j

theorem butterflyTwiddleSum_lt (zeta : Nat) {bBits : Nat → Nat} (hb : ∀ j < 24, bBits j ≤ 1) :
    ∀ n ≤ 24, butterflyTwiddleSum zeta bBits n ≤ n * (mldsaQ - 1) := by
  intro n hn
  induction n with
  | zero => simp [butterflyTwiddleSum]
  | succ n ih =>
    simp only [butterflyTwiddleSum]
    have h1 := ih (by omega)
    have h2 : (2 ^ n * zeta) % mldsaQ < mldsaQ := Nat.mod_lt _ (by unfold mldsaQ; decide)
    have h3 := hb n (by omega)
    have h4 : (2 ^ n * zeta) % mldsaQ * bBits n ≤ mldsaQ - 1 := by
      rcases (show bBits n = 0 ∨ bBits n = 1 by omega) with eq | eq <;> simp [eq] <;> omega
    have : (n + 1) * (mldsaQ - 1) = n * (mldsaQ - 1) + (mldsaQ - 1) := by rw [Nat.succ_mul]
    omega

theorem butterflyTwiddleSum_mod_q (zeta : Nat) (bBits : Nat → Nat) (n : Nat) :
    butterflyTwiddleSum zeta bBits n % mldsaQ = (zeta * packBits bBits n) % mldsaQ := by
  induction n with
  | zero => simp [butterflyTwiddleSum, packBits]
  | succ n ih =>
    simp only [butterflyTwiddleSum, packBits]
    rw [Nat.add_mod, ih, ← Nat.add_mod, Nat.mul_add]
    have hterm : ((2 ^ n * zeta) % mldsaQ * bBits n) % mldsaQ = (zeta * (bBits n * 2 ^ n)) % mldsaQ := by
      rw [Nat.mod_mul_mod]
      congr 1
      rw [Nat.mul_comm (2 ^ n) zeta, Nat.mul_assoc, Nat.mul_comm (2 ^ n) (bBits n)]
    rw [Nat.add_mod, hterm, ← Nat.add_mod]

structure ButterflyRowSat (zeta a : Nat) (bBits k1Bits k2Bits a2Bits b2Bits : Nat → Nat) : Prop where
  aBound : a < 2 ^ 25
  bBools : ∀ j < 24, bBits j = 0 ∨ bBits j = 1
  k1Bools : ∀ j < 5, k1Bits j = 0 ∨ k1Bits j = 1
  k2Bools : ∀ j < 5, k2Bits j = 0 ∨ k2Bits j = 1
  a2Bools : ∀ j < 23, a2Bits j = 0 ∨ a2Bits j = 1
  b2Bools : ∀ j < 23, b2Bits j = 0 ∨ b2Bits j = 1
  -- Exact BabyBear field equations from `MlTable::Butterfly`
  eqAdd : (((a : Int) + (butterflyTwiddleSum zeta bBits 24 : Int)
            - (packBits k1Bits 5 : Int) * (mldsaQ : Int) - (packBits a2Bits 23 : Int)) % (modulus : Int)) = 0
  eqSub : (((a : Int) - (butterflyTwiddleSum zeta bBits 24 : Int)
            + (packBits k2Bits 5 : Int) * (mldsaQ : Int) - (packBits b2Bits 23 : Int)) % (modulus : Int)) = 0

theorem butterfly_sound {zeta a : Nat} {bBits k1Bits k2Bits a2Bits b2Bits : Nat → Nat}
    (h : ButterflyRowSat zeta a bBits k1Bits k2Bits a2Bits b2Bits) :
    let b := packBits bBits 24
    let a2 := packBits a2Bits 23
    let b2 := packBits b2Bits 23
    a2 < 2 ^ 23 ∧ b2 < 2 ^ 23 ∧
    ((a2 : Int) - ((a : Int) + (zeta : Int) * (b : Int))) % (mldsaQ : Int) = 0 ∧
    ((b2 : Int) - ((a : Int) - (zeta : Int) * (b : Int))) % (mldsaQ : Int) = 0 := by
  have hs_le : butterflyTwiddleSum zeta bBits 24 ≤ 24 * (mldsaQ - 1) :=
    butterflyTwiddleSum_lt zeta (fun j hj => by rcases h.bBools j hj with h0 | h1 <;> omega) 24 (Nat.le_refl 24)
  have hk1_lt : packBits k1Bits 5 < 32 := packBits_lt (fun j hj => by rcases h.k1Bools j hj with h0 | h1 <;> omega)
  have hk2_lt : packBits k2Bits 5 < 32 := packBits_lt (fun j hj => by rcases h.k2Bools j hj with h0 | h1 <;> omega)
  have ha2_lt : packBits a2Bits 23 < 2 ^ 23 := packBits_lt (fun j hj => by rcases h.a2Bools j hj with h0 | h1 <;> omega)
  have hb2_lt : packBits b2Bits 23 < 2 ^ 23 := packBits_lt (fun j hj => by rcases h.b2Bools j hj with h0 | h1 <;> omega)
  have ha_lt := h.aBound
  -- Over BabyBear (`p = 2013265921`), both sums lie strictly inside `(-p/2, p/2)`, so both hold over `Int`!
  have hAddInt : (a : Int) + (butterflyTwiddleSum zeta bBits 24 : Int) =
      (packBits k1Bits 5 : Int) * (mldsaQ : Int) + (packBits a2Bits 23 : Int) := by
    have hz : ((a : Int) + (butterflyTwiddleSum zeta bBits 24 : Int)
              - ((packBits k1Bits 5 : Int) * (mldsaQ : Int) + (packBits a2Bits 23 : Int))) % (modulus : Int) = 0 := by
      have := h.eqAdd
      have hsub : (a : Int) + (butterflyTwiddleSum zeta bBits 24 : Int)
                - ((packBits k1Bits 5 : Int) * (mldsaQ : Int) + (packBits a2Bits 23 : Int)) =
                (a : Int) + (butterflyTwiddleSum zeta bBits 24 : Int)
                - (packBits k1Bits 5 : Int) * (mldsaQ : Int) - (packBits a2Bits 23 : Int) := by omega
      rw [hsub]; exact this
    exact int_eq_of_mod_babybear
      (by unfold mldsaQ at hs_le; unfold modulus; omega)
      (by unfold modulus mldsaQ; omega) hz
  have hSubInt : (a : Int) + (packBits k2Bits 5 : Int) * (mldsaQ : Int) =
      (butterflyTwiddleSum zeta bBits 24 : Int) + (packBits b2Bits 23 : Int) := by
    have hz : ((a : Int) + (packBits k2Bits 5 : Int) * (mldsaQ : Int)
              - ((butterflyTwiddleSum zeta bBits 24 : Int) + (packBits b2Bits 23 : Int))) % (modulus : Int) = 0 := by
      have := h.eqSub
      have hsub : (a : Int) + (packBits k2Bits 5 : Int) * (mldsaQ : Int)
                - ((butterflyTwiddleSum zeta bBits 24 : Int) + (packBits b2Bits 23 : Int)) =
                (a : Int) - (butterflyTwiddleSum zeta bBits 24 : Int)
                + (packBits k2Bits 5 : Int) * (mldsaQ : Int) - (packBits b2Bits 23 : Int) := by omega
      rw [hsub]; exact this
    exact int_eq_of_mod_babybear
      (by unfold modulus mldsaQ; omega)
      (by unfold mldsaQ at hs_le; unfold modulus; omega) hz
  have hs_mod := butterflyTwiddleSum_mod_q zeta bBits 24
  have hs_int : ((butterflyTwiddleSum zeta bBits 24 : Int) - (zeta : Int) * (packBits bBits 24 : Int)) % (mldsaQ : Int) = 0 := by
    have h1 : (butterflyTwiddleSum zeta bBits 24 : Int) % (mldsaQ : Int) =
              ((zeta * packBits bBits 24 : Nat) : Int) % (mldsaQ : Int) := by
      exact_mod_cast hs_mod
    rw [Int.natCast_mul] at h1
    rw [Int.sub_emod, h1, Int.sub_self, Int.zero_emod]
  refine ⟨ha2_lt, hb2_lt, ?_, ?_⟩
  · have : (packBits a2Bits 23 : Int) - ((a : Int) + (zeta : Int) * (packBits bBits 24 : Int)) =
        ((butterflyTwiddleSum zeta bBits 24 : Int) - (zeta : Int) * (packBits bBits 24 : Int)) -
        (packBits k1Bits 5 : Int) * (mldsaQ : Int) := by omega
    rw [this, Int.sub_emod, hs_int, Int.mul_emod_left, Int.sub_self, Int.zero_emod]
  · have : (packBits b2Bits 23 : Int) - ((a : Int) - (zeta : Int) * (packBits bBits 24 : Int)) =
        (packBits k2Bits 5 : Int) * (mldsaQ : Int) -
        ((butterflyTwiddleSum zeta bBits 24 : Int) - (zeta : Int) * (packBits bBits 24 : Int)) := by omega
    rw [this, Int.sub_emod, hs_int, Int.mul_emod_left, Int.sub_self, Int.zero_emod]

-- =============================================================================
-- 3. MlTable::Mac — Integer-exact base-`2^12` NTT identity (`tables.rs` lines 1313-1341)
-- =============================================================================

structure MacRowSat (lo hi : Nat → Nat) (k0 k1 k2 : Nat) (e0 e1 : Int) : Prop where
  loBound : ∀ o < 11, lo o < 4096
  hiBound : ∀ o < 11, hi o < 4096
  k0Bound : k0 < 4096
  k1Bound : k1 < 4096
  k2Bound : k2 < 16
  e0Bound : -8192 ≤ e0 ∧ e0 < 24576
  e1Bound : -16384 ≤ e1 ∧ e1 < 49152
  -- Exact base-`2^12` column constraints from `MlTable::Mac` (`q = 1 + 2046 * 4096`)
  col0 :
    let p0 : Int :=
      (lo 0 * lo 4 + lo 1 * lo 5 + lo 2 * lo 6 + lo 3 * lo 7 : Nat)
      - (lo 8 * lo 9 : Nat) - (lo 10 : Nat) - (k0 : Nat)
    (p0 - 4096 * e0) % (modulus : Int) = 0
  col1 :
    let p1 : Int :=
      (lo 0 * hi 4 + hi 0 * lo 4 + lo 1 * hi 5 + hi 1 * lo 5 +
       lo 2 * hi 6 + hi 2 * lo 6 + lo 3 * hi 7 + hi 3 * lo 7 : Nat)
      - (lo 8 * hi 9 + hi 8 * lo 9 : Nat) - (hi 10 : Nat)
      - (k0 * 2046 + k1 : Nat)
    (p1 + e0 - 4096 * e1) % (modulus : Int) = 0
  col2 :
    let p2 : Int :=
      (hi 0 * hi 4 + hi 1 * hi 5 + hi 2 * hi 6 + hi 3 * hi 7 : Nat)
      - (hi 8 * hi 9 : Nat) - (k1 * 2046 + k2 : Nat) + 2
    (p2 + e1 - 4096 * 2046 * ((k2 : Int) - 2)) % (modulus : Int) = 0

theorem mac_sound {lo hi : Nat → Nat} {k0 k1 k2 : Nat} {e0 e1 : Int}
    (h : MacRowSat lo hi k0 k1 k2 e0 e1) :
    let op : Nat → Int := fun o => (lo o : Int) + 4096 * (hi o : Int)
    let K : Int := (k0 : Int) + 4096 * (k1 : Int) + 4096 * 4096 * (k2 : Int)
    (op 0 * op 4 + op 1 * op 5 + op 2 * op 6 + op 3 * op 7 - op 8 * op 9 - op 10) =
      (K - (2 ^ 25 : Int)) * (mldsaQ : Int) ∧
    (op 0 * op 4 + op 1 * op 5 + op 2 * op 6 + op 3 * op 7 - op 8 * op 9 - op 10) % (mldsaQ : Int) = 0 := by
  have hl0 := h.loBound 0 (by decide); have hh0 := h.hiBound 0 (by decide)
  have hl1 := h.loBound 1 (by decide); have hh1 := h.hiBound 1 (by decide)
  have hl2 := h.loBound 2 (by decide); have hh2 := h.hiBound 2 (by decide)
  have hl3 := h.loBound 3 (by decide); have hh3 := h.hiBound 3 (by decide)
  have hl4 := h.loBound 4 (by decide); have hh4 := h.hiBound 4 (by decide)
  have hl5 := h.loBound 5 (by decide); have hh5 := h.hiBound 5 (by decide)
  have hl6 := h.loBound 6 (by decide); have hh6 := h.hiBound 6 (by decide)
  have hl7 := h.loBound 7 (by decide); have hh7 := h.hiBound 7 (by decide)
  have hl8 := h.loBound 8 (by decide); have hh8 := h.hiBound 8 (by decide)
  have hl9 := h.loBound 9 (by decide); have hh9 := h.hiBound 9 (by decide)
  have hl10 := h.loBound 10 (by decide); have hh10 := h.hiBound 10 (by decide)
  have hk0 := h.k0Bound; have hk1 := h.k1Bound; have hk2 := h.k2Bound
  have he0 := h.e0Bound; have he1 := h.e1Bound
  -- Bounds for products of 12-bit limbs (< 4096 * 4096 = 16,777,216)
  have mul_lt : ∀ a b : Nat, a < 4096 → b < 4096 → a * b < 16777216 := by
    intro a b ha hb
    have h1 := Nat.mul_le_mul (Nat.le_of_lt_succ (by omega : a < 4096)) (Nat.le_of_lt_succ (by omega : b < 4096))
    omega
  have m04 := mul_lt _ _ hl0 hl4; have m15 := mul_lt _ _ hl1 hl5; have m26 := mul_lt _ _ hl2 hl6
  have m37 := mul_lt _ _ hl3 hl7; have m89 := mul_lt _ _ hl8 hl9
  have p04 := mul_lt _ _ hl0 hh4; have q04 := mul_lt _ _ hh0 hl4
  have p15 := mul_lt _ _ hl1 hh5; have q15 := mul_lt _ _ hh1 hl5
  have p26 := mul_lt _ _ hl2 hh6; have q26 := mul_lt _ _ hh2 hl6
  have p37 := mul_lt _ _ hl3 hh7; have q37 := mul_lt _ _ hh3 hl7
  have p89 := mul_lt _ _ hl8 hh9; have q89 := mul_lt _ _ hh8 hl9
  have r04 := mul_lt _ _ hh0 hh4; have r15 := mul_lt _ _ hh1 hh5; have r26 := mul_lt _ _ hh2 hh6
  have r37 := mul_lt _ _ hh3 hh7; have r89 := mul_lt _ _ hh8 hh9
  -- Every column residual lies strictly inside `(-p/2, p/2)` (since `p/2 > 10^9`), so all 3 hold over `Int`!
  have hc0 : ((lo 0 * lo 4 + lo 1 * lo 5 + lo 2 * lo 6 + lo 3 * lo 7 : Nat) : Int)
      - ((lo 8 * lo 9 : Nat) : Int) - (lo 10 : Int) - (k0 : Int) = 4096 * e0 := by
    exact int_eq_of_mod_babybear (by unfold modulus; omega) (by unfold modulus; omega) h.col0
  have hc1 : ((lo 0 * hi 4 + hi 0 * lo 4 + lo 1 * hi 5 + hi 1 * lo 5 +
       lo 2 * hi 6 + hi 2 * lo 6 + lo 3 * hi 7 + hi 3 * lo 7 : Nat) : Int)
      - ((lo 8 * hi 9 + hi 8 * lo 9 : Nat) : Int) - (hi 10 : Int)
      - ((k0 * 2046 + k1 : Nat) : Int) + e0 = 4096 * e1 := by
    exact int_eq_of_mod_babybear (by unfold modulus; omega) (by unfold modulus; omega) h.col1
  have hc2 : ((hi 0 * hi 4 + hi 1 * hi 5 + hi 2 * hi 6 + hi 3 * hi 7 : Nat) : Int)
      - ((hi 8 * hi 9 : Nat) : Int) - ((k1 * 2046 + k2 : Nat) : Int) + 2 + e1 =
      4096 * 2046 * ((k2 : Int) - 2) := by
    exact int_eq_of_mod_babybear (by unfold modulus; omega) (by unfold modulus; omega) h.col2
  -- Telescopic combination: `col0 + 4096 * col1 + 4096^2 * col2` cancels `e0` and `e1`!
  have hcomb :
      (((lo 0 : Int) + 4096 * (hi 0 : Int)) * ((lo 4 : Int) + 4096 * (hi 4 : Int)) +
       ((lo 1 : Int) + 4096 * (hi 1 : Int)) * ((lo 5 : Int) + 4096 * (hi 5 : Int)) +
       ((lo 2 : Int) + 4096 * (hi 2 : Int)) * ((lo 6 : Int) + 4096 * (hi 6 : Int)) +
       ((lo 3 : Int) + 4096 * (hi 3 : Int)) * ((lo 7 : Int) + 4096 * (hi 7 : Int)) -
       ((lo 8 : Int) + 4096 * (hi 8 : Int)) * ((lo 9 : Int) + 4096 * (hi 9 : Int)) -
       ((lo 10 : Int) + 4096 * (hi 10 : Int))) =
      (((k0 : Int) + 4096 * (k1 : Int) + 4096 * 4096 * (k2 : Int)) - (2 ^ 25 : Int)) * (mldsaQ : Int) := by
    have hq : (mldsaQ : Int) = 1 + 4096 * 2046 := by unfold mldsaQ; decide
    rw [hq]
    push_cast at hc0 hc1 hc2
    have hmul : ∀ a b c d : Int, (a + 4096 * b) * (c + 4096 * d) =
        a * c + 4096 * (a * d + b * c) + 16777216 * (b * d) := by
      intro a b c d
      simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
      have h1 : 4096 * (a * d) = a * (4096 * d) := by rw [Int.mul_left_comm]
      have h2 : 4096 * (b * c) = 4096 * b * c := by rw [Int.mul_assoc]
      have h3 : 4096 * (b * (4096 * d)) = 16777216 * (b * d) := by
        calc 4096 * (b * (4096 * d)) = 4096 * (4096 * (b * d)) := congrArg (4096 * ·) (Int.mul_left_comm b 4096 d)
          _ = (4096 * 4096) * (b * d) := (Int.mul_assoc ..).symm
          _ = 16777216 * (b * d) := rfl
      rw [← h1, h3]; omega
    rw [hmul, hmul, hmul, hmul, hmul]
    have hK : ((k0 : Int) + 4096 * (k1 : Int) + 4096 * 4096 * (k2 : Int) - (2 ^ 25 : Int)) * (1 + 4096 * 2046) =
        (k0 : Int) + 4096 * ((k0 : Int) * 2046 + (k1 : Int)) +
        16777216 * ((k1 : Int) * 2046 + (k2 : Int) - 2 + 4096 * 2046 * ((k2 : Int) - 2)) := by
      omega
    rw [hK]
    omega
  refine ⟨hcomb, ?_⟩
  rw [hcomb, Int.mul_emod_left]

-- =============================================================================
-- 4. MlTable::Expand — Rejection sampling exactness `cand < q` (`tables.rs` lines 1364-1380)
-- =============================================================================

structure ExpandCandSat (cb : Nat → Nat) (tp : Nat → Nat) (nz inv : Nat) : Prop where
  cbBools : ∀ i < 23, cb i = 0 ∨ cb i = 1
  nzBool : nz = 0 ∨ nz = 1
  tp0 : tp 0 = cb 13 * cb 14
  tpStep : ∀ j, 1 ≤ j → j < 9 → tp j = tp (j - 1) * cb (14 + j)
  nzZero : (packBits cb 13 * (1 - nz)) % modulus = 0
  nzInv : (nz * fSub (fMul (packBits cb 13) inv) 1) % modulus = 0

theorem expand_reject_sound {cb tp : Nat → Nat} {nz inv : Nat}
    (h : ExpandCandSat cb tp nz inv) :
    let cand := packBits cb 23
    let acc := 1 - tp 8 * nz
    (acc = 0 ∨ acc = 1) ∧ (acc = 1 ↔ cand < mldsaQ) := by
  have hcb_le : ∀ i < 23, cb i ≤ 1 := fun i hi => by rcases h.cbBools i hi with h0 | h1 <;> omega
  have hlow_lt : packBits cb 13 < 8192 := packBits_lt (fun i hi => hcb_le i (by omega))
  have htop_lt : packBits (fun k => cb (13 + k)) 10 < 1024 := packBits_lt (fun k hk => hcb_le (13 + k) (by omega))
  have hsplit : packBits cb 23 = packBits cb 13 + 8192 * packBits (fun k => cb (13 + k)) 10 := by
    simpa using packBits_split cb 13 10
  -- Prove `tp 8 = 1 ↔ ∀ j < 10, cb (13 + j) = 1 ↔ packBits (fun k => cb (13 + k)) 10 = 1023`.
  have htp_ind : ∀ m < 9, (tp m = 0 ∨ tp m = 1) ∧ (tp m = 1 ↔ ∀ k ≤ m + 1, cb (13 + k) = 1) := by
    intro m hm
    induction m with
    | zero =>
      rw [h.tp0]
      rcases h.cbBools 13 (by decide) with h13 | h13 <;> rcases h.cbBools 14 (by decide) with h14 | h14
      · refine ⟨Or.inl (by simp [h13, h14]), ⟨by simp [h13, h14], fun hall => by have h0 := hall 0 (by omega); simp [h13] at h0⟩⟩
      · refine ⟨Or.inl (by simp [h13, h14]), ⟨by simp [h13, h14], fun hall => by have h0 := hall 0 (by omega); simp [h13] at h0⟩⟩
      · refine ⟨Or.inl (by simp [h13, h14]), ⟨by simp [h13, h14], fun hall => by have h0 := hall 1 (by omega); simp [h14] at h0⟩⟩
      · refine ⟨Or.inr (by simp [h13, h14]), ⟨fun _ k hk => by rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> assumption, fun _ => by simp [h13, h14]⟩⟩
    | succ m ih =>
      obtain ⟨h01, hiff⟩ := ih (by omega)
      rw [h.tpStep (m + 1) (by omega) hm, Nat.add_sub_cancel]
      rcases h01 with ht0 | ht1 <;> rcases h.cbBools (14 + (m + 1)) (by omega) with hc0 | hc1
      · refine ⟨Or.inl (by simp [ht0, hc0]), ⟨by simp [ht0, hc0], fun hall => by have := hiff.mpr (fun k hk => hall k (by omega)); omega⟩⟩
      · refine ⟨Or.inl (by simp [ht0, hc1]), ⟨by simp [ht0, hc1], fun hall => by have := hiff.mpr (fun k hk => hall k (by omega)); omega⟩⟩
      · refine ⟨Or.inl (by simp [ht1, hc0]), ⟨by simp [ht1, hc0], fun hall => by
          have h0 := hall (m + 2) (by omega)
          rw [show 13 + (m + 2) = 14 + (m + 1) by omega] at h0
          omega⟩⟩
      · refine ⟨Or.inr (by simp [ht1, hc1]), ⟨fun _ k hk => ?_, fun _ => by simp [ht1, hc1]⟩⟩
        by_cases hle : k ≤ m + 1
        · exact hiff.mp ht1 k hle
        · have hk_eq : k = m + 2 := by omega
          subst hk_eq; simpa [show 13 + (m + 2) = 14 + (m + 1) by omega] using hc1
  obtain ⟨htp8_01, htp8_iff⟩ := htp_ind 8 (by decide)
  have htop_1023 : packBits (fun k => cb (13 + k)) 10 = 1023 ↔ ∀ k < 10, cb (13 + k) = 1 := by
    have hall1 : packBits (fun _ => 1) 10 = 1023 := by decide
    constructor
    · intro heq k hk
      have := packBits_inj (fun j hj => hcb_le (13 + j) (by omega)) (fun _ _ => by omega) (heq.trans hall1.symm) k hk
      exact this
    · intro hall
      rw [← hall1]
      exact packBits_congr hall
  have hnz_iff : nz = 1 ↔ packBits cb 13 ≠ 0 := by
    rcases h.nzBool with h0 | h1
    · constructor
      · intro h'; omega
      · intro hne
        have hz := h.nzZero
        rw [h0, Nat.sub_zero, Nat.mul_one, Nat.mod_eq_of_lt (by unfold modulus; omega)] at hz
        exact absurd hz hne
    · constructor
      · intro _ hz
        have hi := h.nzInv
        rw [h1, Nat.one_mul, hz] at hi
        unfold fSub fMul at hi
        rw [Nat.zero_mul, Nat.zero_mod] at hi
        revert hi; unfold modulus; decide
      · intro _; exact h1
  have htp8_1023 : tp 8 = 1 ↔ packBits (fun k => cb (13 + k)) 10 = 1023 := by
    rw [htp8_iff, htop_1023]
    constructor <;> intro hall k hk <;> exact hall k (by omega)
  refine ⟨?_, ?_⟩
  · rcases htp8_01 with h0 | h1
    · rw [h0, Nat.zero_mul]; exact Or.inr rfl
    · rcases h.nzBool with n0 | n1
      · rw [h1, n0, Nat.mul_zero]; exact Or.inr rfl
      · rw [h1, n1, Nat.mul_one]; exact Or.inl rfl
  · unfold mldsaQ
    rw [hsplit]
    rcases htp8_01 with ht0 | ht1 <;> rcases h.nzBool with n0 | n1
    · simp only [ht0, n0, Nat.zero_mul, Nat.sub_zero, true_iff]
      have hne : packBits (fun k => cb (13 + k)) 10 ≠ 1023 := fun he => by have := htp8_1023.mpr he; omega
      omega
    · simp only [ht0, n1, Nat.zero_mul, Nat.sub_zero, true_iff]
      have hne : packBits (fun k => cb (13 + k)) 10 ≠ 1023 := fun he => by have := htp8_1023.mpr he; omega
      omega
    · simp only [ht1, n0, Nat.mul_zero, Nat.sub_zero, true_iff]
      have hz : packBits cb 13 = 0 := by
        apply Classical.byContradiction; intro hne; have := hnz_iff.mpr hne; omega
      omega
    · simp only [ht1, n1, Nat.mul_one, Nat.sub_self, show (0 : Nat) ≠ 1 by decide, false_iff]
      have htop_eq := htp8_1023.mp ht1
      have hlow_nz := hnz_iff.mp n1
      omega

-- =============================================================================
-- 5. MlTable::T1 — 10-bit unpacking × `2^13` (`tables.rs` lines 1456-1470)
-- =============================================================================

theorem t1_unpack_sound {bits : Nat → Nat} (hb : ∀ i < 320, bits i = 0 ∨ bits i = 1) :
    ∀ k < 32,
      let coeff := packBits (fun j => bits (10 * k + j)) 10 * 2 ^ mldsaD
      coeff < 2 ^ 23 ∧ coeff < mldsaQ := by
  intro k hk
  have h10 : packBits (fun j => bits (10 * k + j)) 10 < 1024 :=
    packBits_lt (fun j hj => by rcases hb (10 * k + j) (by omega) with h0 | h1 <;> omega)
  unfold mldsaD mldsaQ
  omega

-- =============================================================================
-- 6. MlTable::Hint — `UseHint` decomposition & `∑ h ≤ ω = 80` (`tables.rs` lines 1480-1526)
-- =============================================================================

def twoGamma2 : Nat := 2 * mldsaGamma2 -- 190464

structure HintCoeffSat (r1 r1c e44 inv44 u uc pos v hbit : Nat) (mm : Int) (w1 w1c : Nat) : Prop where
  r1Lt : r1 < 64
  r1cLt : r1c < 64
  e44Bool : e44 = 0 ∨ e44 = 1
  r1Sum : (r1 + r1c) % modulus = 44 % modulus
  e44Zero : (((r1 : Int) - 44) * (e44 : Int)) % (modulus : Int) = 0
  e44Inv : (((e44 : Int) - 1 + ((r1 : Int) - 44) * (inv44 : Int)) % (modulus : Int)) = 0
  uLt : u < 2 ^ 18
  ucLt : uc < 2 ^ 18
  uSum : (u + uc) % modulus = (twoGamma2 - 1) % modulus
  posBool : pos = 0 ∨ pos = 1
  vLt : v < 2 ^ 17
  vEq :
    let r0p : Int := (u : Int) - ((mldsaGamma2 - 1 : Nat) : Int) - (e44 : Int)
    (((v : Int) - (pos : Int) * (r0p - 1) - (1 - (pos : Int)) * (-r0p)) % (modulus : Int)) = 0
  hBool : hbit = 0 ∨ hbit = 1
  mmVals : mm = -1 ∨ mm = 0 ∨ mm = 1
  w1Lt : w1 < 64
  w1cLt : w1c < 64
  w1Sum : (w1 + w1c) % modulus = 43 % modulus
  w1Eq :
    let r1p : Int := (r1 : Int) - (e44 : Int) * 44
    let raw : Int := r1p + (hbit : Int) * ((pos : Int) * 2 - 1)
    (((w1 : Int) - raw - mm * 44) % (modulus : Int)) = 0

theorem hint_coeff_sound {r1 r1c e44 inv44 u uc pos v hbit w1 w1c : Nat} {mm : Int}
    (h : HintCoeffSat r1 r1c e44 inv44 u uc pos v hbit mm w1 w1c) :
    let r0 : Int := (u : Int) - ((mldsaGamma2 - 1 : Nat) : Int)
    let r0p : Int := r0 - (e44 : Int)
    let r1p : Int := (r1 : Int) - (e44 : Int) * 44
    r1 ≤ 44 ∧ (e44 = 1 ↔ r1 = 44) ∧
    -(mldsaGamma2 : Int) < r0 ∧ r0 ≤ (mldsaGamma2 : Int) ∧
    (pos = 1 ↔ 0 < r0p) ∧
    w1 ≤ 43 ∧
    ((w1 : Int) - (r1p + (hbit : Int) * (if 0 < r0p then 1 else -1))) % 44 = 0 := by
  have hr1_sum : r1 + r1c = 44 := by
    have := h.r1Sum; unfold modulus at this
    rw [Nat.mod_eq_of_lt (by have := h.r1Lt; have := h.r1cLt; omega), Nat.mod_eq_of_lt (by decide)] at this
    exact this
  have hr1_le : r1 ≤ 44 := by omega
  have he44_iff : e44 = 1 ↔ r1 = 44 := by
    rcases h.e44Bool with h0 | h1
    · constructor
      · intro h'; omega
      · intro hr44
        have hi := h.e44Inv
        rw [h0, hr44] at hi
        unfold modulus at hi; omega
    · constructor
      · intro _
        have hz := h.e44Zero
        rw [h1] at hz
        unfold modulus at hz; omega
      · intro _; exact h1
  have hu_sum : u + uc = twoGamma2 - 1 := by
    have := h.uSum; unfold modulus twoGamma2 mldsaGamma2 at this
    rw [Nat.mod_eq_of_lt (by have := h.uLt; have := h.ucLt; omega), Nat.mod_eq_of_lt (by decide)] at this
    exact this
  have hu_le : u ≤ twoGamma2 - 1 := by omega
  have hr0_lo : -(mldsaGamma2 : Int) < (u : Int) - ((mldsaGamma2 - 1 : Nat) : Int) := by
    unfold mldsaGamma2; omega
  have hr0_hi : (u : Int) - ((mldsaGamma2 - 1 : Nat) : Int) ≤ (mldsaGamma2 : Int) := by
    unfold twoGamma2 mldsaGamma2 at hu_le; unfold mldsaGamma2; omega
  have hv_int : (v : Int) = (pos : Int) * (((u : Int) - ((mldsaGamma2 - 1 : Nat) : Int) - (e44 : Int)) - 1) +
      (1 - (pos : Int)) * (-((u : Int) - ((mldsaGamma2 - 1 : Nat) : Int) - (e44 : Int))) := by
    have hv := h.vEq
    dsimp only [] at hv
    have hsub : (v : Int) - ((pos : Int) * (((u : Int) - ((mldsaGamma2 - 1 : Nat) : Int) - (e44 : Int)) - 1) +
        (1 - (pos : Int)) * (-((u : Int) - ((mldsaGamma2 - 1 : Nat) : Int) - (e44 : Int)))) =
        (v : Int) - (pos : Int) * (((u : Int) - ((mldsaGamma2 - 1 : Nat) : Int) - (e44 : Int)) - 1) -
        (1 - (pos : Int)) * (-((u : Int) - ((mldsaGamma2 - 1 : Nat) : Int) - (e44 : Int))) := by omega
    rw [← hsub] at hv
    have hv_lt := h.vLt
    have hu_lt := h.uLt
    rcases h.posBool with p0 | p1 <;> rcases h.e44Bool with e0 | e1
    · exact int_eq_of_mod_babybear (by unfold modulus; omega) (by rw [p0, e0]; unfold modulus mldsaGamma2; omega) hv
    · exact int_eq_of_mod_babybear (by unfold modulus; omega) (by rw [p0, e1]; unfold modulus mldsaGamma2; omega) hv
    · exact int_eq_of_mod_babybear (by unfold modulus; omega) (by rw [p1, e0]; unfold modulus mldsaGamma2; omega) hv
    · exact int_eq_of_mod_babybear (by unfold modulus; omega) (by rw [p1, e1]; unfold modulus mldsaGamma2; omega) hv
  have hpos_iff : pos = 1 ↔ 0 < (u : Int) - ((mldsaGamma2 - 1 : Nat) : Int) - (e44 : Int) := by
    rcases h.posBool with p0 | p1
    · rw [p0] at hv_int; simp at hv_int; constructor <;> intro <;> omega
    · rw [p1] at hv_int; simp at hv_int; constructor <;> intro <;> omega
  have hw1_sum : w1 + w1c = 43 := by
    have := h.w1Sum; unfold modulus at this
    rw [Nat.mod_eq_of_lt (by have := h.w1Lt; have := h.w1cLt; omega), Nat.mod_eq_of_lt (by decide)] at this
    exact this
  have hw1_le : w1 ≤ 43 := by omega
  have hw1_int : (w1 : Int) = ((r1 : Int) - (e44 : Int) * 44) +
      (hbit : Int) * ((pos : Int) * 2 - 1) + mm * 44 := by
    have hw := h.w1Eq
    dsimp only [] at hw
    have hsub : (w1 : Int) - (((r1 : Int) - (e44 : Int) * 44) + (hbit : Int) * ((pos : Int) * 2 - 1) + mm * 44) =
        (w1 : Int) - (((r1 : Int) - (e44 : Int) * 44) + (hbit : Int) * ((pos : Int) * 2 - 1)) - mm * 44 := by omega
    rw [← hsub] at hw
    have h1 := h.e44Bool; have h2 := h.hBool; have h3 := h.posBool; have h4 := h.mmVals
    exact int_eq_of_mod_babybear (by unfold modulus; omega)
      (by unfold modulus; rcases h1 with e0 | e1 <;> rcases h2 with hb0 | hb1 <;> rcases h3 with p0 | p1 <;> rcases h4 with m1 | m2 | m3 <;> simp_all <;> omega) hw
  refine ⟨hr1_le, he44_iff, hr0_lo, hr0_hi, hpos_iff, hw1_le, ?_⟩
  have hsign : (pos : Int) * 2 - 1 = if 0 < (u : Int) - ((mldsaGamma2 - 1 : Nat) : Int) - (e44 : Int) then 1 else -1 := by
    by_cases hgt : 0 < (u : Int) - ((mldsaGamma2 - 1 : Nat) : Int) - (e44 : Int)
    · have hp1 := hpos_iff.mpr hgt; rw [if_pos hgt, hp1]; decide
    · have hp0 : pos = 0 := by rcases h.posBool with p0 | p1; exact p0; exact absurd (hpos_iff.mp p1) hgt
      rw [if_neg hgt, hp0]; decide
  rw [hw1_int, hsign]
  omega

-- 7-bit slack check proving total hint count `∑ h ≤ ω = 80` (`chunk.rs` lines 299-301).
theorem hint_omega_sound {hints : Nat} {slackBits : Nat → Nat}
    (hmax : hints ≤ mldsaK * mldsaN)
    (hbools : ∀ i < 7, slackBits i = 0 ∨ slackBits i = 1)
    (hslack : (((mldsaOmega : Int) - (hints : Int)) - (packBits slackBits 7 : Int)) % (modulus : Int) = 0) :
    hints ≤ mldsaOmega := by
  have hs_lt : packBits slackBits 7 < 128 :=
    packBits_lt (fun i hi => by rcases hbools i hi with h0 | h1 <;> omega)
  have heq : (mldsaOmega : Int) - (hints : Int) = (packBits slackBits 7 : Int) :=
    int_eq_of_mod_babybear
      (by unfold mldsaK mldsaN at hmax; unfold modulus mldsaOmega; omega)
      (by unfold modulus; omega) hslack
  omega

-- =============================================================================
-- 7. Combined ML-DSA-44 Slot Verification Soundness (`chunk.rs` `verify_slot`)
-- =============================================================================

-- Transaction message framing `M' = 0 || 11 || "ghost/tx/v1" || msg` (FIPS 204 §5.2).
def txFramedMessage (msg : List Nat) : List Nat :=
  [0, mldsaTxContext.length] ++ mldsaTxContext ++ msg

theorem txFramedMessage_injective {m₁ m₂ : List Nat}
    (heq : txFramedMessage m₁ = txFramedMessage m₂) :
    m₁ = m₂ := by
  unfold txFramedMessage at heq
  exact List.append_cancel_left heq

-- Combined ML-DSA-44 slot witness & AIR satisfaction linking all circuit sub-checks
-- to `key_id = tr[0..32]` and `μ = SHAKE256(tr || 0 || 11 || "ghost/tx/v1" || msg, 64)`.
structure MldsaSlotSat
    (shake256 : List Nat → Nat → List Nat)
    (keyId : List Nat) (txMsg : List Nat)
    (pk : List Nat) (cTilde : List Nat)
    (zBits : Fin 4 → Fin 256 → (Nat → Nat))
    (aMat zHat : Fin 4 → Fin 4 → Fin 256 → Nat)
    (cHat t1Hat wHat : Fin 4 → Fin 256 → Nat)
    (macLo macHi : Fin 4 → Fin 256 → (Nat → Nat))
    (macK0 macK1 macK2 : Fin 4 → Fin 256 → Nat)
    (macE0 macE1 : Fin 4 → Fin 256 → Int)
    (hintBits : Fin 4 → Fin 256 → Nat)
    (w1Encoded : List Nat)
    (slackBits : Nat → Nat) : Prop where
  pkLen : pk.length = mldsaPkBytes
  cTildeLen : cTilde.length = mldsaCTildeBytes
  -- Step 1: `tr = SHAKE256(pk, 64)` and `keyId = tr[0..32]`
  keyIdBound : keyId = (shake256 pk 64).take mldsaKeyIdBytes
  -- Step 2: `‖z‖_∞ < γ₁ - β` via `MlTable::Z` on all `4 × 256 = 1024` coefficients
  zRows : ∀ (s : Fin 4) (i : Fin 256), ZRowSat (zBits s i)
  -- Step 3: NTT-domain `MlTable::Mac` check on all `4 × 256 = 1024` coefficients
  macRows : ∀ (r : Fin 4) (i : Fin 256),
    MacRowSat (macLo r i) (macHi r i) (macK0 r i) (macK1 r i) (macK2 r i) (macE0 r i) (macE1 r i) ∧
    (∀ s : Fin 4, macLo r i s.val + 4096 * macHi r i s.val = aMat r s i) ∧
    (∀ s : Fin 4, macLo r i (4 + s.val) + 4096 * macHi r i (4 + s.val) = zHat r s i) ∧
    macLo r i 8 + 4096 * macHi r i 8 = cHat r i ∧
    macLo r i 9 + 4096 * macHi r i 9 = t1Hat r i ∧
    macLo r i 10 + 4096 * macHi r i 10 = wHat r i
  -- Step 4: Hint budget `∑ h ≤ ω = 80` via 7-bit slack check
  hintBools : ∀ (r : Fin 4) (i : Fin 256), hintBits r i = 0 ∨ hintBits r i = 1
  slackBools : ∀ j < 7, slackBits j = 0 ∨ slackBits j = 1
  hintBudget :
    let totalHints := sumN (fun idx =>
      if hidx : idx < 1024 then
        hintBits ⟨idx / 256, by omega⟩ ⟨idx % 256, Nat.mod_lt _ (by decide)⟩
      else 0) 1024
    (((mldsaOmega : Int) - (totalHints : Int)) - (packBits slackBits 7 : Int)) % (modulus : Int) = 0
  -- Step 5: Challenge hash equality `c̃' = SHAKE256(μ || w1Encode(w1'), 32) = c̃`
  challengeMatch :
    let tr := shake256 pk 64
    let mu := shake256 (tr ++ txFramedMessage txMsg) 64
    shake256 (mu ++ w1Encoded) 32 = cTilde

theorem mldsa_slot_sound
    {shake256 : List Nat → Nat → List Nat}
    {keyId txMsg pk cTilde : List Nat}
    {zBits : Fin 4 → Fin 256 → (Nat → Nat)}
    {aMat zHat : Fin 4 → Fin 4 → Fin 256 → Nat}
    {cHat t1Hat wHat : Fin 4 → Fin 256 → Nat}
    {macLo macHi : Fin 4 → Fin 256 → (Nat → Nat)}
    {macK0 macK1 macK2 : Fin 4 → Fin 256 → Nat}
    {macE0 macE1 : Fin 4 → Fin 256 → Int}
    {hintBits : Fin 4 → Fin 256 → Nat}
    {w1Encoded : List Nat}
    {slackBits : Nat → Nat}
    (h : MldsaSlotSat shake256 keyId txMsg pk cTilde zBits aMat zHat cHat t1Hat wHat
      macLo macHi macK0 macK1 macK2 macE0 macE1 hintBits w1Encoded slackBits) :
    -- 1. Key identity bound to `SHAKE256(pk, 64)[0..32]`
    keyId = (shake256 pk 64).take 32 ∧
    -- 2. Every `z` coefficient satisfies `|z| < γ₁ - β`
    (∀ (s : Fin 4) (i : Fin 256),
      let zSigned : Int := (packBits (zBits s i) 18 : Int) - (mldsaZShift : Int);
      -((mldsaGamma1 - mldsaBeta : Nat) : Int) < zSigned ∧
      zSigned < ((mldsaGamma1 - mldsaBeta : Nat) : Int)) ∧
    -- 3. Every NTT-domain polynomial equation holds mod `q = 8380417`
    (∀ (r : Fin 4) (i : Fin 256),
      ((aMat r ⟨0, by decide⟩ i : Int) * (zHat r ⟨0, by decide⟩ i : Int) +
       (aMat r ⟨1, by decide⟩ i : Int) * (zHat r ⟨1, by decide⟩ i : Int) +
       (aMat r ⟨2, by decide⟩ i : Int) * (zHat r ⟨2, by decide⟩ i : Int) +
       (aMat r ⟨3, by decide⟩ i : Int) * (zHat r ⟨3, by decide⟩ i : Int) -
       (cHat r i : Int) * (t1Hat r i : Int) - (wHat r i : Int)) % (mldsaQ : Int) = 0) ∧
    -- 4. Total hint count is at most `ω = 80`
    (sumN (fun idx =>
      if hidx : idx < 1024 then
        hintBits ⟨idx / 256, by omega⟩ ⟨idx % 256, Nat.mod_lt _ (by decide)⟩
      else 0) 1024 ≤ mldsaOmega) ∧
    -- 5. Challenge hash equals `SHAKE256(μ || w1Encode(w1'), 32)` with `ghost/tx/v1` framing
    shake256 (shake256 (shake256 pk 64 ++ txFramedMessage txMsg) 64 ++ w1Encoded) 32 = cTilde := by
  refine ⟨h.keyIdBound, ?_, ?_, ?_, h.challengeMatch⟩
  · intro s i
    have hz := z_norm_sound (h.zRows s i)
    exact ⟨hz.2.1, hz.2.2.1⟩
  · intro r i
    obtain ⟨hmac, hA, hZ, hC, hT, hW⟩ := h.macRows r i
    have hms := (mac_sound hmac).2
    have hcast : ∀ k, ((macLo r i k : Int) + 4096 * (macHi r i k : Int)) = ((macLo r i k + 4096 * macHi r i k : Nat) : Int) := by
      intro k; rw [Int.natCast_add, Int.natCast_mul]; rfl
    have hz0 : macLo r i 4 + 4096 * macHi r i 4 = zHat r ⟨0, by decide⟩ i := hZ ⟨0, by decide⟩
    have hz1 : macLo r i 5 + 4096 * macHi r i 5 = zHat r ⟨1, by decide⟩ i := hZ ⟨1, by decide⟩
    have hz2 : macLo r i 6 + 4096 * macHi r i 6 = zHat r ⟨2, by decide⟩ i := hZ ⟨2, by decide⟩
    have hz3 : macLo r i 7 + 4096 * macHi r i 7 = zHat r ⟨3, by decide⟩ i := hZ ⟨3, by decide⟩
    dsimp only [] at hms
    rw [hcast 0, hcast 1, hcast 2, hcast 3, hcast 4, hcast 5, hcast 6, hcast 7, hcast 8, hcast 9, hcast 10] at hms
    rw [hA ⟨0, by decide⟩, hA ⟨1, by decide⟩, hA ⟨2, by decide⟩, hA ⟨3, by decide⟩,
        hz0, hz1, hz2, hz3, hC, hT, hW] at hms
    exact hms
  · have hle : sumN (fun idx =>
        if hidx : idx < 1024 then
          hintBits ⟨idx / 256, by omega⟩ ⟨idx % 256, Nat.mod_lt _ (by decide)⟩
        else 0) 1024 ≤ mldsaK * mldsaN := by
      have h1024 : ∀ m ≤ 1024,
          sumN (fun idx =>
            if hidx : idx < 1024 then
              hintBits ⟨idx / 256, by omega⟩ ⟨idx % 256, Nat.mod_lt _ (by decide)⟩
            else 0) m ≤ m := by
        intro m hm
        induction m with
        | zero => simp [sumN]
        | succ m ih =>
          simp only [sumN]
          have hlt : m < 1024 := by omega
          simp only [hlt, ↓reduceDIte]
          have hb := h.hintBools ⟨m / 256, by omega⟩ ⟨m % 256, Nat.mod_lt _ (by decide)⟩
          have := ih (by omega)
          omega
      exact h1024 1024 (Nat.le_refl 1024)
    exact hint_omega_sound hle h.slackBools h.hintBudget

end Ghost.Circuits

#print axioms Ghost.Circuits.mldsa_geometry_exact
#print axioms Ghost.Circuits.z_norm_sound
#print axioms Ghost.Circuits.z_norm_complete
#print axioms Ghost.Circuits.butterfly_sound
#print axioms Ghost.Circuits.mac_sound
#print axioms Ghost.Circuits.expand_reject_sound
#print axioms Ghost.Circuits.t1_unpack_sound
#print axioms Ghost.Circuits.hint_coeff_sound
#print axioms Ghost.Circuits.hint_omega_sound
#print axioms Ghost.Circuits.txFramedMessage_injective
#print axioms Ghost.Circuits.mldsa_slot_sound
