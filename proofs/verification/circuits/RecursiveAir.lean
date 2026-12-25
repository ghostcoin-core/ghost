/- Formalization and soundness/completeness proofs for:
   1. Poseidon2 width-24 AIR over BabyBear (4 initial full + 21 partial + 4 final full = 29 rounds,
      degree-3 `x^7` S-box decomposition, 450 columns, 426 row constraints, swap-bit wiring).
   2. Recursive layer child-verifier wiring (layer tag domain separation, active-slot monotonicity
      & exact prefix count, conditional running-digest fold, multi-layer composition, and LogUp
      wire-bus balance across the 5 layer tables `Wires, Arith, Perm, Bits, Pack`). -/
import FieldArith

namespace Ghost.Circuits

-- =============================================================================
-- Part 1: Poseidon2 Width-24 AIR over BabyBear (`proofs/src/layers/poseidon2.rs`)
-- =============================================================================

theorem poseidon2_geometry_exact :
    p2Width = 24 ∧
    p2Rate + p2Capacity = p2Width ∧
    p2HalfFullRounds = 4 ∧
    p2PartialRounds = 21 ∧
    p2FullRounds = 2 * p2HalfFullRounds ∧
    p2TotalRounds = p2FullRounds + p2PartialRounds ∧
    p2PermCols = p2Width + 2 * p2HalfFullRounds * (2 * p2Width) + p2PartialRounds * 2 ∧
    p2OutputStart = p2PermCols - p2Width ∧
    p2RowConstraints = p2PermCols - p2Width ∧
    layerTable_perm_mainWidth = p2PermCols + 2 * p2DigestElems + 1 ∧
    layerTable_perm_constraints = p2RowConstraints + 2 * p2DigestElems + 1 ∧
    layerPublics = layerBindingElems + 2 * p2DigestElems + 1 := by
  decide

-- Degree-3 S-box `x^7` decomposition over BabyBear.
def fPow7 (x : Nat) : Nat :=
  let x2 := fMul x x
  let x3 := fMul x2 x
  let x6 := fMul x3 x3
  fMul x6 x

def fCube (x : Nat) : Nat := fMul (fMul x x) x

theorem fPow7_eq_pow (x : Nat) : fPow7 x = x ^ 7 % modulus := by
  unfold fPow7 fMul
  simp only [Nat.mul_mod_mod, Nat.mod_mul_mod]
  congr 1
  have h : x ^ 7 = x * x * x * (x * x * x) * x := by
    simp [Nat.pow_succ, Nat.mul_assoc]
  rw [h]

theorem sbox7_decomp_sound {x cube y : Nat}
    (hc : cube < modulus) (hy : y < modulus)
    (h1 : fSub cube (fCube x) = 0)
    (h2 : fSub y (fMul (fMul cube cube) x) = 0) :
    cube = fCube x ∧ y = fPow7 x := by
  have hc_eq : cube = fCube x :=
    (fSub_eq_zero_iff hc (Nat.mod_lt _ (by unfold modulus; decide))).mp h1
  have hy_eq : y = fMul (fMul cube cube) x :=
    (fSub_eq_zero_iff hy (Nat.mod_lt _ (by unfold modulus; decide))).mp h2
  refine ⟨hc_eq, ?_⟩
  rw [hy_eq, hc_eq]
  rfl

theorem sbox7_decomp_complete (x : Nat) :
    fSub (fCube x) (fCube x) = 0 ∧
    fSub (fPow7 x) (fMul (fMul (fCube x) (fCube x)) x) = 0 := by
  constructor
  · exact (fSub_eq_zero_iff (Nat.mod_lt _ (by unfold modulus; decide))
      (Nat.mod_lt _ (by unfold modulus; decide))).mpr rfl
  · exact (fSub_eq_zero_iff (Nat.mod_lt _ (by unfold modulus; decide))
      (Nat.mod_lt _ (by unfold modulus; decide))).mpr rfl

-- External 4x4 MDS matrix `[[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]]` matching `poseidon2::mat4`.
def mat4Lane (x0 x1 x2 x3 : Nat) : Nat → Nat
  | 0 => (2 * x0 + 3 * x1 + x2 + x3) % modulus
  | 1 => (x0 + 2 * x1 + 3 * x2 + x3) % modulus
  | 2 => (x0 + x1 + 2 * x2 + 3 * x3) % modulus
  | 3 => (3 * x0 + x1 + x2 + 2 * x3) % modulus
  | _ => 0

def mat4Fast (x0 x1 x2 x3 : Nat) : Nat → Nat
  | 0 =>
    let t01 := fAdd x0 x1
    let t23 := fAdd x2 x3
    let t0123 := fAdd t01 t23
    let t01123 := fAdd t0123 x1
    fAdd t01123 t01
  | 1 =>
    let t01 := fAdd x0 x1
    let t23 := fAdd x2 x3
    let t0123 := fAdd t01 t23
    let t01123 := fAdd t0123 x1
    fAdd t01123 (fAdd x2 x2)
  | 2 =>
    let t01 := fAdd x0 x1
    let t23 := fAdd x2 x3
    let t0123 := fAdd t01 t23
    let t01233 := fAdd t0123 x3
    fAdd t01233 t23
  | 3 =>
    let t01 := fAdd x0 x1
    let t23 := fAdd x2 x3
    let t0123 := fAdd t01 t23
    let t01233 := fAdd t0123 x3
    fAdd t01233 (fAdd x0 x0)
  | _ => 0

-- Prove that Plonky3's addition-chain `mat4` equals the explicit 4x4 MDS matrix `[[2,3,1,1],...]`.
theorem mat4Fast_eq_mat4Lane (x0 x1 x2 x3 : Nat) :
    ∀ k < 4, mat4Fast x0 x1 x2 x3 k = mat4Lane x0 x1 x2 x3 k := by
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
  · unfold mat4Fast mat4Lane fAdd
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]
    apply congrArg (· % modulus)
    omega

-- External linear layer over width 24: 6 blocks of `mat4`, then add column sum mod 4.
def extBlockState (s : Nat → Nat) (i : Nat) : Nat :=
  let b := 4 * (i / 4)
  mat4Lane (s b) (s (b + 1)) (s (b + 2)) (s (b + 3)) (i % 4)

def externalLinear (s : Nat → Nat) (i : Nat) : Nat :=
  let m := extBlockState s
  let k := i % 4
  let colSum := m k + m (4 + k) + m (8 + k) + m (12 + k) + m (16 + k) + m (20 + k)
  (m i + colSum) % modulus

theorem externalLinear_lt (s : Nat → Nat) (i : Nat) : externalLinear s i < modulus :=
  Nat.mod_lt _ (by unfold modulus; decide)

theorem externalLinear_congr {s₁ s₂ : Nat → Nat} (h : ∀ i < 24, s₁ i = s₂ i) :
    ∀ i < 24, externalLinear s₁ i = externalLinear s₂ i := by
  intro i hi
  have hm : ∀ j < 24, extBlockState s₁ j = extBlockState s₂ j := by
    intro j hj
    unfold extBlockState
    dsimp only []
    rw [h (4 * (j / 4)) (by omega), h (4 * (j / 4) + 1) (by omega),
        h (4 * (j / 4) + 2) (by omega), h (4 * (j / 4) + 3) (by omega)]
  unfold externalLinear
  dsimp only []
  have hk : i % 4 < 4 := Nat.mod_lt i (by decide)
  rw [hm i hi, hm (i % 4) (by omega), hm (4 + i % 4) (by omega), hm (8 + i % 4) (by omega),
      hm (12 + i % 4) (by omega), hm (16 + i % 4) (by omega), hm (20 + i % 4) (by omega)]

-- Internal linear layer `state[i] := sum(state) + diag[i] * state[i]`.
def internalLinear (diag : Nat → Nat) (s : Nat → Nat) (i : Nat) : Nat :=
  (sumN s 24 + s i * diag i) % modulus

theorem internalLinear_lt (diag s : Nat → Nat) (i : Nat) : internalLinear diag s i < modulus :=
  Nat.mod_lt _ (by unfold modulus; decide)

theorem sumN_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i = g i) :
    sumN f n = sumN g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem internalLinear_congr {diag s₁ s₂ : Nat → Nat} (h : ∀ i < 24, s₁ i = s₂ i) :
    ∀ i < 24, internalLinear diag s₁ i = internalLinear diag s₂ i := by
  intro i hi
  unfold internalLinear
  rw [sumN_congr h, h i hi]

-- Functional specification of Poseidon2 width-24 rounds.
structure Poseidon2Params where
  rcInit : Nat → Nat → Nat   -- 4 × 24 external initial round constants
  rcInt : Nat → Nat          -- 21 internal round constants
  rcFinal : Nat → Nat → Nat  -- 4 × 24 external final round constants
  diag : Nat → Nat           -- 24 internal diagonal entries

def p2FullRound (rc : Nat → Nat) (s : Nat → Nat) : Nat → Nat :=
  externalLinear (fun i => fPow7 (fAdd (s i) (rc i)))

def p2PartialRound (diag : Nat → Nat) (rc : Nat) (s : Nat → Nat) : Nat → Nat :=
  internalLinear diag (fun i => if i = 0 then fPow7 (fAdd (s 0) rc) else s i)

def p2RunFull (rcTable : Nat → Nat → Nat) : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, s => s
  | r + 1, s => p2FullRound (rcTable r) (p2RunFull rcTable r s)

def p2RunPartial (diag : Nat → Nat) (rcTable : Nat → Nat) : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, s => s
  | r + 1, s => p2PartialRound diag (rcTable r) (p2RunPartial diag rcTable r s)

def poseidon2Permute (p : Poseidon2Params) (inp : Nat → Nat) : Nat → Nat :=
  let s0 := externalLinear inp
  let s1 := p2RunFull p.rcInit p2HalfFullRounds s0
  let s2 := p2RunPartial p.diag p.rcInt p2PartialRounds s1
  p2RunFull p.rcFinal p2HalfFullRounds s2

-- Exact 450-column AIR layout offsets matching `poseidon2::eval_row`.
def p2InitCol (r : Nat) : Nat := 24 + 48 * r               -- r ∈ 0..3: cubes at +0..23, post at +24..47
def p2IntCol (r : Nat) : Nat := 24 + 4 * 48 + 2 * r        -- r ∈ 0..20: cube at +0, y at +1
def p2FinalCol (r : Nat) : Nat := 24 + 4 * 48 + 21 * 2 + 48 * r -- r ∈ 0..3: cubes at +0..23, post at +24..47

theorem p2_col_layout_exact :
    p2InitCol 0 = 24 ∧ p2IntCol 0 = 216 ∧ p2FinalCol 0 = 258 ∧
    p2FinalCol 3 + 24 = p2OutputStart ∧ p2FinalCol 3 + 48 = p2PermCols := by
  decide

-- Exact AIR state inside partial rounds (linear expression in row columns, never stored).
def p2IntState (p : Poseidon2Params) (row : Nat → Nat) : Nat → (Nat → Nat)
  | 0 => fun i => row (p2InitCol 3 + 24 + i)
  | r + 1 =>
    let prev := p2IntState p row r
    let y := row (p2IntCol r + 1)
    internalLinear p.diag (fun i => if i = 0 then y else prev i)

-- Exact 426 degree-<=3 row constraints of `poseidon2::eval_row`.
structure Poseidon2RowSat (p : Poseidon2Params) (row : Nat → Nat) : Prop where
  canonical : ∀ c < p2PermCols, row c < modulus
  -- 4 initial full rounds (4 × 48 = 192 constraints)
  initRounds : ∀ r < 4,
    let st : Nat → Nat := fun i => if r = 0 then externalLinear (fun k => row k) i else row (p2InitCol (r - 1) + 24 + i)
    (∀ i < 24,
      let x := fAdd (st i) (p.rcInit r i)
      fSub (row (p2InitCol r + i)) (fCube x) = 0) ∧
    (∀ i < 24,
      let sbox := fun j => fMul (fMul (row (p2InitCol r + j)) (row (p2InitCol r + j))) (fAdd (st j) (p.rcInit r j))
      fSub (row (p2InitCol r + 24 + i)) (externalLinear sbox i) = 0)
  -- 21 partial rounds (21 × 2 = 42 constraints)
  intRounds : ∀ r < 21,
    let st := p2IntState p row r
    let x := fAdd (st 0) (p.rcInt r)
    fSub (row (p2IntCol r)) (fCube x) = 0 ∧
    fSub (row (p2IntCol r + 1)) (fMul (fMul (row (p2IntCol r)) (row (p2IntCol r))) x) = 0
  -- 4 final full rounds (4 × 48 = 192 constraints; total 192 + 42 + 192 = 426)
  finalRounds : ∀ r < 4,
    let st : Nat → Nat := fun i => if r = 0 then p2IntState p row 21 i else row (p2FinalCol (r - 1) + 24 + i)
    (∀ i < 24,
      let x := fAdd (st i) (p.rcFinal r i)
      fSub (row (p2FinalCol r + i)) (fCube x) = 0) ∧
    (∀ i < 24,
      let sbox := fun j => fMul (fMul (row (p2FinalCol r + j)) (row (p2FinalCol r + j))) (fAdd (st j) (p.rcFinal r j))
      fSub (row (p2FinalCol r + 24 + i)) (externalLinear sbox i) = 0)

-- Soundness of the 450-column Poseidon2 width-24 AIR!
theorem poseidon2_air_sound {p : Poseidon2Params} {row : Nat → Nat}
    (h : Poseidon2RowSat p row) :
    ∀ i < 24, row (p2OutputStart + i) = poseidon2Permute p (fun k => row k) i := by
  -- Phase 1: 4 initial full rounds
  have hInit : ∀ r, r ≤ 4 → ∀ i < 24,
      (if r = 0 then externalLinear (fun k => row k) i else row (p2InitCol (r - 1) + 24 + i)) =
        p2RunFull p.rcInit r (externalLinear (fun k => row k)) i := by
    intro r hr
    induction r with
    | zero => intro i _; rfl
    | succ r ih =>
      have hr4 : r < 4 := by omega
      have hprev := ih (by omega)
      obtain ⟨hcube, hpost⟩ := h.initRounds r hr4
      have hst_eq : ∀ j < 24,
          (if r = 0 then externalLinear (fun k => row k) j else row (p2InitCol (r - 1) + 24 + j)) =
            p2RunFull p.rcInit r (externalLinear (fun k => row k)) j := hprev
      have hsbox_eq : ∀ j < 24,
          fMul (fMul (row (p2InitCol r + j)) (row (p2InitCol r + j)))
               (fAdd (if r = 0 then externalLinear (fun k => row k) j else row (p2InitCol (r - 1) + 24 + j)) (p.rcInit r j)) =
            fPow7 (fAdd (p2RunFull p.rcInit r (externalLinear (fun k => row k)) j) (p.rcInit r j)) := by
        intro j hj
        have hcj_lt : row (p2InitCol r + j) < modulus := h.canonical _ (by unfold p2InitCol p2PermCols; omega)
        have hcj := (fSub_eq_zero_iff hcj_lt (Nat.mod_lt _ (by unfold modulus; decide))).mp (hcube j hj)
        dsimp only [] at hcj
        rw [hcj, hst_eq j hj]; rfl
      intro i hi
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hp_lt : row (p2InitCol r + 24 + i) < modulus := h.canonical _ (by unfold p2InitCol p2PermCols; omega)
      have hpi := (fSub_eq_zero_iff hp_lt (externalLinear_lt _ _)).mp (hpost i hi)
      rw [hpi]
      exact externalLinear_congr hsbox_eq i hi
  -- Phase 2: 21 partial rounds
  have hInt : ∀ r, r ≤ 21 → ∀ i < 24,
      p2IntState p row r i =
        p2RunPartial p.diag p.rcInt r (p2RunFull p.rcInit 4 (externalLinear (fun k => row k))) i := by
    intro r hr
    induction r with
    | zero =>
      intro i hi
      simpa [p2IntState, p2RunPartial] using hInit 4 (Nat.le_refl 4) i hi
    | succ r ih =>
      have hr21 : r < 21 := by omega
      have hprev := ih (by omega)
      obtain ⟨hcube, hy⟩ := h.intRounds r hr21
      have hc_lt : row (p2IntCol r) < modulus := h.canonical _ (by unfold p2IntCol p2PermCols; omega)
      have hy_lt : row (p2IntCol r + 1) < modulus := h.canonical _ (by unfold p2IntCol p2PermCols; omega)
      have hy_eq := (sbox7_decomp_sound hc_lt hy_lt hcube hy).2
      have harg : ∀ j < 24,
          (if j = 0 then row (p2IntCol r + 1) else p2IntState p row r j) =
            (if j = 0 then fPow7 (fAdd (p2RunPartial p.diag p.rcInt r (p2RunFull p.rcInit 4 (externalLinear (fun k => row k))) 0) (p.rcInt r))
             else p2RunPartial p.diag p.rcInt r (p2RunFull p.rcInit 4 (externalLinear (fun k => row k))) j) := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; simp only [↓reduceIte, hy_eq, hprev 0 (by decide)]
        · simp only [hj0, ↓reduceIte, hprev j hj]
      intro i hi
      exact internalLinear_congr harg i hi
  -- Phase 3: 4 final full rounds
  have hFinal : ∀ r, r ≤ 4 → ∀ i < 24,
      (if r = 0 then p2IntState p row 21 i else row (p2FinalCol (r - 1) + 24 + i)) =
        p2RunFull p.rcFinal r
          (p2RunPartial p.diag p.rcInt 21 (p2RunFull p.rcInit 4 (externalLinear (fun k => row k)))) i := by
    intro r hr
    induction r with
    | zero =>
      intro i hi
      simpa [p2RunFull] using hInt 21 (Nat.le_refl 21) i hi
    | succ r ih =>
      have hr4 : r < 4 := by omega
      have hprev := ih (by omega)
      obtain ⟨hcube, hpost⟩ := h.finalRounds r hr4
      have hsbox_eq : ∀ j < 24,
          fMul (fMul (row (p2FinalCol r + j)) (row (p2FinalCol r + j)))
               (fAdd (if r = 0 then p2IntState p row 21 j else row (p2FinalCol (r - 1) + 24 + j)) (p.rcFinal r j)) =
            fPow7 (fAdd (p2RunFull p.rcFinal r
              (p2RunPartial p.diag p.rcInt 21 (p2RunFull p.rcInit 4 (externalLinear (fun k => row k)))) j) (p.rcFinal r j)) := by
        intro j hj
        have hcj_lt : row (p2FinalCol r + j) < modulus := h.canonical _ (by unfold p2FinalCol p2PermCols; omega)
        have hcj := (fSub_eq_zero_iff hcj_lt (Nat.mod_lt _ (by unfold modulus; decide))).mp (hcube j hj)
        dsimp only [] at hcj
        rw [hcj, hprev j hj]; rfl
      intro i hi
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hp_lt : row (p2FinalCol r + 24 + i) < modulus := h.canonical _ (by unfold p2FinalCol p2PermCols; omega)
      have hpi := (fSub_eq_zero_iff hp_lt (externalLinear_lt _ _)).mp (hpost i hi)
      rw [hpi]
      exact externalLinear_congr hsbox_eq i hi
  intro i hi
  have h4 := hFinal 4 (Nat.le_refl 4) i hi
  simp only [show (4 : Nat) ≠ 0 by decide, ↓reduceIte] at h4
  have hoff : p2OutputStart + i = p2FinalCol 3 + 24 + i := by unfold p2OutputStart p2FinalCol; omega
  rw [hoff]
  exact h4

-- Honest witness row builder and completeness for Poseidon2 width-24 AIR.
def buildPoseidon2Row (p : Poseidon2Params) (inp : Nat → Nat) (c : Nat) : Nat :=
  let s0 := externalLinear (fun i => inp i % modulus)
  if c < 24 then inp c % modulus
  else if c < 216 then
    let r := (c - 24) / 48
    let k := (c - 24) % 48
    let st := p2RunFull p.rcInit r s0
    if k < 24 then fCube (fAdd (st k) (p.rcInit r k))
    else p2FullRound (p.rcInit r) st (k - 24)
  else if c < 258 then
    let r := (c - 216) / 2
    let k := (c - 216) % 2
    let st := p2RunPartial p.diag p.rcInt r (p2RunFull p.rcInit 4 s0)
    let x := fAdd (st 0) (p.rcInt r)
    if k = 0 then fCube x else fPow7 x
  else if c < 450 then
    let r := (c - 258) / 48
    let k := (c - 258) % 48
    let st := p2RunFull p.rcFinal r (p2RunPartial p.diag p.rcInt 21 (p2RunFull p.rcInit 4 s0))
    if k < 24 then fCube (fAdd (st k) (p.rcFinal r k))
    else p2FullRound (p.rcFinal r) st (k - 24)
  else 0

private theorem fSub_self_zero {x : Nat} (hx : x < modulus) : fSub x x = 0 :=
  (fSub_eq_zero_iff hx hx).mpr rfl

theorem poseidon2_air_complete (p : Poseidon2Params) (inp : Nat → Nat)
    (hinp : ∀ i < 24, inp i < modulus) :
    Poseidon2RowSat p (buildPoseidon2Row p inp) ∧
    ∀ i < 24, buildPoseidon2Row p inp (p2OutputStart + i) = poseidon2Permute p inp i := by
  let row := buildPoseidon2Row p inp
  let s0 := externalLinear (fun i => inp i % modulus)
  let s1 := p2RunFull p.rcInit 4 s0
  let s2 := p2RunPartial p.diag p.rcInt 21 s1
  have hrow_inp : ∀ i < 24, row i = inp i % modulus := by
    intro i hi; simp [row, buildPoseidon2Row, hi]
  have hs0_ext : ∀ i < 24, externalLinear (fun k => row k) i = s0 i :=
    externalLinear_congr hrow_inp
  have hrow_initCube : ∀ r < 4, ∀ i < 24,
      row (p2InitCol r + i) = fCube (fAdd (p2RunFull p.rcInit r s0 i) (p.rcInit r i)) := by
    intro r hr i hi
    unfold row buildPoseidon2Row p2InitCol
    have h1 : ¬(24 + 48 * r + i < 24) := by omega
    have h2 : 24 + 48 * r + i < 216 := by omega
    have hdiv : (24 + 48 * r + i - 24) / 48 = r := by
      have : 24 + 48 * r + i - 24 = i + 48 * r := by omega
      rw [this, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod : (24 + 48 * r + i - 24) % 48 = i := by
      have : 24 + 48 * r + i - 24 = i + 48 * r := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    simp only [h1, h2, ↓reduceIte, hdiv, hmod, hi, s0]
  have hrow_initPost : ∀ r < 4, ∀ i < 24,
      row (p2InitCol r + 24 + i) = p2RunFull p.rcInit (r + 1) s0 i := by
    intro r hr i hi
    unfold row buildPoseidon2Row p2InitCol
    have h1 : ¬(24 + 48 * r + 24 + i < 24) := by omega
    have h2 : 24 + 48 * r + 24 + i < 216 := by omega
    have hdiv : (24 + 48 * r + 24 + i - 24) / 48 = r := by
      have : 24 + 48 * r + 24 + i - 24 = (24 + i) + 48 * r := by omega
      rw [this, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod : (24 + 48 * r + 24 + i - 24) % 48 = 24 + i := by
      have : 24 + 48 * r + 24 + i - 24 = (24 + i) + 48 * r := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hnot : ¬(24 + i < 24) := by omega
    have hsub : 24 + i - 24 = i := by omega
    simp only [h1, h2, ↓reduceIte, hdiv, hmod, hnot, hsub, s0, p2RunFull]
  have hrow_intCube : ∀ r < 21,
      row (p2IntCol r) = fCube (fAdd (p2RunPartial p.diag p.rcInt r s1 0) (p.rcInt r)) := by
    intro r hr
    unfold row buildPoseidon2Row p2IntCol
    have h1 : ¬(24 + 4 * 48 + 2 * r < 24) := by omega
    have h2 : ¬(24 + 4 * 48 + 2 * r < 216) := by omega
    have h3 : 24 + 4 * 48 + 2 * r < 258 := by omega
    have hdiv : (24 + 4 * 48 + 2 * r - 216) / 2 = r := by omega
    have hmod : (24 + 4 * 48 + 2 * r - 216) % 2 = 0 := by omega
    simp only [h1, h2, h3, ↓reduceIte, hdiv, hmod, s0, s1]
  have hrow_intY : ∀ r < 21,
      row (p2IntCol r + 1) = fPow7 (fAdd (p2RunPartial p.diag p.rcInt r s1 0) (p.rcInt r)) := by
    intro r hr
    unfold row buildPoseidon2Row p2IntCol
    have h1 : ¬(24 + 4 * 48 + 2 * r + 1 < 24) := by omega
    have h2 : ¬(24 + 4 * 48 + 2 * r + 1 < 216) := by omega
    have h3 : 24 + 4 * 48 + 2 * r + 1 < 258 := by omega
    have hdiv : (24 + 4 * 48 + 2 * r + 1 - 216) / 2 = r := by omega
    have hmod : (24 + 4 * 48 + 2 * r + 1 - 216) % 2 = 1 := by omega
    simp only [h1, h2, h3, ↓reduceIte, hdiv, hmod, show (1 : Nat) ≠ 0 by decide, s0, s1]
  have hrow_finalCube : ∀ r < 4, ∀ i < 24,
      row (p2FinalCol r + i) = fCube (fAdd (p2RunFull p.rcFinal r s2 i) (p.rcFinal r i)) := by
    intro r hr i hi
    unfold row buildPoseidon2Row p2FinalCol
    have h1 : ¬(24 + 4 * 48 + 21 * 2 + 48 * r + i < 24) := by omega
    have h2 : ¬(24 + 4 * 48 + 21 * 2 + 48 * r + i < 216) := by omega
    have h3 : ¬(24 + 4 * 48 + 21 * 2 + 48 * r + i < 258) := by omega
    have h4 : 24 + 4 * 48 + 21 * 2 + 48 * r + i < 450 := by omega
    have hdiv : (24 + 4 * 48 + 21 * 2 + 48 * r + i - 258) / 48 = r := by
      have : 24 + 4 * 48 + 21 * 2 + 48 * r + i - 258 = i + 48 * r := by omega
      rw [this, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod : (24 + 4 * 48 + 21 * 2 + 48 * r + i - 258) % 48 = i := by
      have : 24 + 4 * 48 + 21 * 2 + 48 * r + i - 258 = i + 48 * r := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    simp only [h1, h2, h3, h4, ↓reduceIte, hdiv, hmod, hi, s0, s1, s2]
  have hrow_finalPost : ∀ r < 4, ∀ i < 24,
      row (p2FinalCol r + 24 + i) = p2RunFull p.rcFinal (r + 1) s2 i := by
    intro r hr i hi
    unfold row buildPoseidon2Row p2FinalCol
    have h1 : ¬(24 + 4 * 48 + 21 * 2 + 48 * r + 24 + i < 24) := by omega
    have h2 : ¬(24 + 4 * 48 + 21 * 2 + 48 * r + 24 + i < 216) := by omega
    have h3 : ¬(24 + 4 * 48 + 21 * 2 + 48 * r + 24 + i < 258) := by omega
    have h4 : 24 + 4 * 48 + 21 * 2 + 48 * r + 24 + i < 450 := by omega
    have hdiv : (24 + 4 * 48 + 21 * 2 + 48 * r + 24 + i - 258) / 48 = r := by
      have : 24 + 4 * 48 + 21 * 2 + 48 * r + 24 + i - 258 = (24 + i) + 48 * r := by omega
      rw [this, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod : (24 + 4 * 48 + 21 * 2 + 48 * r + 24 + i - 258) % 48 = 24 + i := by
      have : 24 + 4 * 48 + 21 * 2 + 48 * r + 24 + i - 258 = (24 + i) + 48 * r := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hnot : ¬(24 + i < 24) := by omega
    have hsub : 24 + i - 24 = i := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte, hdiv, hmod, hnot, hsub, s0, s1, s2, p2RunFull]
  have hintState_eq : ∀ r ≤ 21, ∀ i < 24,
      p2IntState p row r i = p2RunPartial p.diag p.rcInt r s1 i := by
    intro r hr
    induction r with
    | zero =>
      intro i hi
      simpa [p2IntState, p2RunPartial, s1] using hrow_initPost 3 (by decide) i hi
    | succ r ih =>
      intro i hi
      have hr21 : r < 21 := by omega
      have hprev := ih (by omega)
      have hy := hrow_intY r hr21
      apply internalLinear_congr
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0; simp only [↓reduceIte, hy]
      · simp only [hj0, ↓reduceIte, hprev j hj]
      exact hi
  have hsat : Poseidon2RowSat p row := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c _
      unfold row buildPoseidon2Row
      by_cases h1 : c < 24
      · simp only [h1, ↓reduceIte]; exact Nat.mod_lt _ (by unfold modulus; decide)
      by_cases h2 : c < 216
      · simp only [h1, h2, ↓reduceIte]; split
        · exact Nat.mod_lt _ (by unfold modulus; decide)
        · exact externalLinear_lt _ _
      by_cases h3 : c < 258
      · simp only [h1, h2, h3, ↓reduceIte]; split <;> exact Nat.mod_lt _ (by unfold modulus; decide)
      by_cases h4 : c < 450
      · simp only [h1, h2, h3, h4, ↓reduceIte]; split
        · exact Nat.mod_lt _ (by unfold modulus; decide)
        · exact externalLinear_lt _ _
      · simp only [h1, h2, h3, h4, ↓reduceIte]; unfold modulus; decide
    · intro r hr
      have hst : ∀ j < 24,
          (if r = 0 then externalLinear (fun i => row i) j else row (p2InitCol (r - 1) + 24 + j)) =
            p2RunFull p.rcInit r s0 j := by
        intro j hj
        cases r with
        | zero => simp only [↓reduceIte, p2RunFull]; exact hs0_ext j hj
        | succ r' => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact hrow_initPost r' (by omega) j hj
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · dsimp only []
        rw [hrow_initCube r hr i hi, hst i hi]
        exact fSub_self_zero (Nat.mod_lt _ (by unfold modulus; decide))
      · dsimp only []
        rw [hrow_initPost r hr i hi]
        have hsbox : ∀ j < 24,
            fMul (fMul (row (p2InitCol r + j)) (row (p2InitCol r + j)))
                 (fAdd (if r = 0 then externalLinear (fun k => row k) j else row (p2InitCol (r - 1) + 24 + j)) (p.rcInit r j)) =
              fPow7 (fAdd (p2RunFull p.rcInit r s0 j) (p.rcInit r j)) := by
          intro j hj
          rw [hrow_initCube r hr j hj, hst j hj]; rfl
        rw [externalLinear_congr hsbox i hi]
        exact fSub_self_zero (externalLinear_lt _ _)
    · intro r hr
      dsimp only []
      have hst0 := hintState_eq r (by omega) 0 (by decide)
      rw [hrow_intCube r hr, hrow_intY r hr, hst0]
      exact sbox7_decomp_complete _
    · intro r hr
      have hst : ∀ j < 24,
          (if r = 0 then p2IntState p row 21 j else row (p2FinalCol (r - 1) + 24 + j)) =
            p2RunFull p.rcFinal r s2 j := by
        intro j hj
        cases r with
        | zero => simp only [↓reduceIte, p2RunFull]; exact hintState_eq 21 (Nat.le_refl 21) j hj
        | succ r' => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact hrow_finalPost r' (by omega) j hj
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · dsimp only []
        rw [hrow_finalCube r hr i hi, hst i hi]
        exact fSub_self_zero (Nat.mod_lt _ (by unfold modulus; decide))
      · dsimp only []
        rw [hrow_finalPost r hr i hi]
        have hsbox : ∀ j < 24,
            fMul (fMul (row (p2FinalCol r + j)) (row (p2FinalCol r + j)))
                 (fAdd (if r = 0 then p2IntState p row 21 j else row (p2FinalCol (r - 1) + 24 + j)) (p.rcFinal r j)) =
              fPow7 (fAdd (p2RunFull p.rcFinal r s2 j) (p.rcFinal r j)) := by
          intro j hj
          rw [hrow_finalCube r hr j hj, hst j hj]; rfl
        rw [externalLinear_congr hsbox i hi]
        exact fSub_self_zero (externalLinear_lt _ _)
  refine ⟨hsat, ?_⟩
  intro i hi
  have hsnd := poseidon2_air_sound hsat i hi
  change row (p2OutputStart + i) = poseidon2Permute p inp i
  rw [hsnd]
  unfold poseidon2Permute
  have h1 : ∀ j < 24, externalLinear (fun k => row k) j = externalLinear inp j := by
    intro j hj
    exact externalLinear_congr (fun k hk => by rw [hrow_inp k hk, Nat.mod_eq_of_lt (hinp k hk)]) j hj
  have hfull : ∀ (rcT : Nat → Nat → Nat) (n : Nat) (a b : Nat → Nat),
      (∀ j < 24, a j = b j) → ∀ j < 24, p2RunFull rcT n a j = p2RunFull rcT n b j := by
    intro rcT n a b hab
    induction n with
    | zero => exact hab
    | succ n ih =>
      intro j hj
      exact externalLinear_congr (fun k hk => by rw [ih k hk]) j hj
  have hpart : ∀ (n : Nat) (a b : Nat → Nat),
      (∀ j < 24, a j = b j) → ∀ j < 24, p2RunPartial p.diag p.rcInt n a j = p2RunPartial p.diag p.rcInt n b j := by
    intro n a b hab
    induction n with
    | zero => exact hab
    | succ n ih =>
      intro j hj
      apply internalLinear_congr
      · intro k hk; by_cases hk0 : k = 0 <;> simp [hk0, ih k hk, ih 0 (by decide)]
      · exact hj
  exact hfull p.rcFinal p2HalfFullRounds _ _
    (hpart p2PartialRounds _ _ (hfull p.rcInit p2HalfFullRounds _ _ h1)) i hi

-- Swap-bit wiring soundness for `Table::Perm` (`tables.rs` lines 285-292).
def permSwapPartner (j : Nat) : Nat :=
  if j < 9 then j + 9 else j - 9

theorem perm_swap_sound {actual sent : Nat → Nat} {swap swapEn : Nat}
    (hact : ∀ j < 18, actual j < modulus)
    (hsent : ∀ j < 18, sent j < modulus)
    (hsw_bit : swap = 0 ∨ swap = 1)
    (hgate : (swap * (1 - swapEn)) % modulus = 0)
    (heq : ∀ j < 18,
      (actual j + swap * sent j) % modulus = (sent j + swap * sent (permSwapPartner j)) % modulus) :
    (swapEn = 0 → swap = 0) ∧
    (swap = 0 → ∀ j < 18, actual j = sent j) ∧
    (swap = 1 → ∀ j < 18, actual j = sent (permSwapPartner j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro he0
    rcases hsw_bit with h0 | h1
    · exact h0
    · rw [h1, he0] at hgate
      have : (1 * (1 - 0)) % modulus = 1 := by decide
      omega
  · intro h0 j hj
    have e := heq j hj
    rw [h0, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero] at e
    exact mod_eq_of_lt_modulus (hact j hj) (hsent j hj) e
  · intro h1 j hj
    have e := heq j hj
    rw [h1, Nat.one_mul, Nat.one_mul] at e
    have hp : permSwapPartner j < 18 := by unfold permSwapPartner; split <;> omega
    have hlt1 : actual j + sent j < modulus + modulus := by have := hact j hj; have := hsent j hj; omega
    have hlt2 : sent j + sent (permSwapPartner j) < modulus + modulus := by have := hsent j hj; have := hsent _ hp; omega
    have hsub : fSub (actual j) (sent (permSwapPartner j)) = 0 := by
      unfold fSub
      have hmod : (actual j + sent j) % modulus = (sent j + sent (permSwapPartner j)) % modulus := e
      have h1' := hact j hj
      have h2' := hsent _ hp
      have h3' := hsent j hj
      unfold modulus at hmod h1' h2' h3' ⊢
      omega
    exact (fSub_eq_zero_iff (hact j hj) (hsent _ hp)).mp hsub

-- =============================================================================
-- Part 2: Recursive Layer Child-Verifier Wiring (`bundle.rs`, `tables.rs`, `verifier.rs`)
-- =============================================================================

def layerTagLabel : List Nat := [0x0067686f, 0x0073742d, 0x006c6179, 0x00657273]

structure LayerTag where
  kind : Nat                 -- 1=Batch, 2=Root, 3=Shrink, 4=Chunk
  index : Nat
  protocolVersion : Fin 2 → Nat
  statementVersion : Nat
  chainId : Fin 8 → Nat
  childKey : Fin 9 → Nat

/-- Canonical BabyBear field bounds matching `LayerTag::elements` (`F::from_u32` / `F::from_u8`). -/
def validLayerTag (t : LayerTag) : Prop :=
  t.kind < modulus ∧
  t.index < modulus ∧
  (∀ i : Fin 2, t.protocolVersion i < 256) ∧
  t.statementVersion < 256 ∧
  (∀ i : Fin 8, t.chainId i < 256) ∧
  (∀ i : Fin 9, t.childKey i < modulus)

/-- Exact BabyBear field encoding produced by `LayerTag::elements` in `proofs/src/layers/bundle.rs`:
    every word is reduced modulo `modulus = 2013265921` (`F::from_u32` / `F::from_u8`). -/
def layerTagElems (t : LayerTag) : List Nat :=
  (layerTagLabel ++
  [t.kind, t.index, t.protocolVersion ⟨0, by decide⟩, t.protocolVersion ⟨1, by decide⟩, t.statementVersion] ++
  (List.range 8).map (fun i => if hi : i < 8 then t.chainId ⟨i, hi⟩ else 0) ++
  (List.range 9).map (fun i => if hi : i < 9 then t.childKey ⟨i, hi⟩ else 0)).map (· % modulus)

theorem layerTagElems_length (t : LayerTag) : (layerTagElems t).length = 26 := by
  simp [layerTagElems, layerTagLabel]

-- Without canonical `< modulus` index bounds, `index = 0` and `index = modulus` collide in BabyBear.
theorem layerTag_noncanonical_index_collides (t : LayerTag) :
    layerTagElems { t with index := 0 } = layerTagElems { t with index := modulus } := by
  simp [layerTagElems, layerTagLabel]

-- Layer tag injectivity over canonical BabyBear field elements: any change to kind, canonical
-- index (`< modulus`), protocol version, statement version, chain ID, or canonical child verifier
-- key (`< modulus`) changes the transcript seed `layerTagElems`.
theorem layerTag_injective {t₁ t₂ : LayerTag}
    (hv₁ : validLayerTag t₁) (hv₂ : validLayerTag t₂)
    (heq : layerTagElems t₁ = layerTagElems t₂) :
    t₁.kind = t₂.kind ∧
    t₁.index = t₂.index ∧
    (∀ i : Fin 2, t₁.protocolVersion i = t₂.protocolVersion i) ∧
    t₁.statementVersion = t₂.statementVersion ∧
    (∀ i : Fin 8, t₁.chainId i = t₂.chainId i) ∧
    (∀ i : Fin 9, t₁.childKey i = t₂.childKey i) := by
  have hget : ∀ k : Nat, (layerTagElems t₁)[k]? = (layerTagElems t₂)[k]? := fun k => congrArg (fun l => l[k]?) heq
  have h256 : 256 < modulus := by unfold modulus; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hget 4; simp [layerTagElems, layerTagLabel] at h
    rw [Nat.mod_eq_of_lt hv₁.1, Nat.mod_eq_of_lt hv₂.1] at h; exact h
  · have h := hget 5; simp [layerTagElems, layerTagLabel] at h
    rw [Nat.mod_eq_of_lt hv₁.2.1, Nat.mod_eq_of_lt hv₂.2.1] at h; exact h
  · intro ⟨i, hi⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have h := hget 6; simp [layerTagElems, layerTagLabel] at h
      have b1 : t₁.protocolVersion 0 < modulus := Nat.lt_trans (hv₁.2.2.1 0) h256
      have b2 : t₂.protocolVersion 0 < modulus := Nat.lt_trans (hv₂.2.2.1 0) h256
      rw [Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] at h; exact h
    · have h := hget 7; simp [layerTagElems, layerTagLabel] at h
      have b1 : t₁.protocolVersion 1 < modulus := Nat.lt_trans (hv₁.2.2.1 1) h256
      have b2 : t₂.protocolVersion 1 < modulus := Nat.lt_trans (hv₂.2.2.1 1) h256
      rw [Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] at h; exact h
  · have h := hget 8; simp [layerTagElems, layerTagLabel] at h
    have b1 : t₁.statementVersion < modulus := Nat.lt_trans hv₁.2.2.2.1 h256
    have b2 : t₂.statementVersion < modulus := Nat.lt_trans hv₂.2.2.2.1 h256
    rw [Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] at h; exact h
  · intro ⟨i, hi⟩
    have h := hget (9 + i)
    have h1 : ∀ t : LayerTag, (layerTagElems t)[9 + i]? = some (t.chainId ⟨i, hi⟩ % modulus) := by
      intro t
      unfold layerTagElems layerTagLabel
      rw [List.getElem?_map, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd,
                 Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hi, hi, ↓reduceDIte, Option.map_some]
    rw [h1 t₁, h1 t₂] at h
    have hmod := Option.some.inj h
    have b1 : t₁.chainId ⟨i, hi⟩ < modulus := Nat.lt_trans (hv₁.2.2.2.2.1 ⟨i, hi⟩) h256
    have b2 : t₂.chainId ⟨i, hi⟩ < modulus := Nat.lt_trans (hv₂.2.2.2.2.1 ⟨i, hi⟩) h256
    rw [Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] at hmod
    exact hmod
  · intro ⟨i, hi⟩
    have h := hget (17 + i)
    have h1 : ∀ t : LayerTag, (layerTagElems t)[17 + i]? = some (t.childKey ⟨i, hi⟩ % modulus) := by
      intro t
      unfold layerTagElems layerTagLabel
      rw [List.getElem?_map, List.getElem?_append_right (by simp)]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range,
                 Nat.reduceAdd, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hi, hi, ↓reduceDIte, Option.map_some]
    rw [h1 t₁, h1 t₂] at h
    have hmod := Option.some.inj h
    rw [Nat.mod_eq_of_lt (hv₁.2.2.2.2.2 ⟨i, hi⟩), Nat.mod_eq_of_lt (hv₂.2.2.2.2.2 ⟨i, hi⟩)] at hmod
    exact hmod

-- Active-slot prefix soundness (`bundle::active_bits`):
-- `b_i ∈ {0, 1}` and `b_{i+1} * (1 - b_i) = 0` and `sumN b cap = count`
-- uniquely forces `b_i = 1 ↔ i < count` and `count ≤ cap`!
structure ActiveBitsSat (b : Nat → Nat) (cap count : Nat) : Prop where
  bits : ∀ i < cap, b i = 0 ∨ b i = 1
  mono : ∀ i, i + 1 < cap → b (i + 1) * (1 - b i) = 0
  total : sumN b cap = count

theorem active_bits_prefix {b : Nat → Nat} {cap count : Nat}
    (h : ActiveBitsSat b cap count) :
    count ≤ cap ∧ ∀ i < cap, (b i = 1 ↔ i < count) ∧ (b i = 0 ↔ count ≤ i) := by
  have hmono_down : ∀ i j, i ≤ j → j < cap → b j = 1 → b i = 1 := by
    intro i j hij hj hbj
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      exact hbj
    | succ j ih =>
      by_cases heq : i = j + 1
      · subst heq; exact hbj
      · have hstep := h.mono j hj
        rw [hbj, Nat.one_mul] at hstep
        have hbj0 := h.bits j (by omega)
        have hbj1 : b j = 1 := by omega
        exact ih (by omega) (by omega) hbj1
  have hle : count ≤ cap := by
    rw [← h.total]
    have : ∀ n ≤ cap, sumN b n ≤ n := by
      intro n hn
      induction n with
      | zero => simp [sumN]
      | succ n ih =>
        simp only [sumN]
        have := h.bits n (by omega)
        have := ih (by omega)
        omega
    exact this cap (Nat.le_refl cap)
  have hzero_up : ∀ i j, i ≤ j → j < cap → b i = 0 → b j = 0 := by
    intro i j hij hj hbi
    rcases h.bits j hj with h0 | h1
    · exact h0
    · have := hmono_down i j hij hj h1; omega
  have hsum_ones : ∀ m ≤ cap, (∀ k < m, b k = 1) → sumN b m = m := by
    intro m hm hall
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [sumN, ih (by omega) (fun k hk => hall k (by omega)), hall m (by omega)]
  have hsum_zeros : ∀ a n, a ≤ n → n ≤ cap → (∀ k, a ≤ k → k < n → b k = 0) → sumN b n = sumN b a := by
    intro a n han _ hzs
    induction n with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0
      rfl
    | succ n ih =>
      by_cases heq : a = n + 1
      · subst heq; rfl
      · simp only [sumN, ih (by omega) (by omega) (fun k h1 h2 => hzs k h1 (by omega)), hzs n (by omega) (by omega), Nat.add_zero]
  refine ⟨hle, ?_⟩
  intro i hi
  have h1_iff : b i = 1 ↔ i < count := by
    constructor
    · intro hbi1
      have hall : ∀ k < i + 1, b k = 1 := fun k hk => hmono_down k i (by omega) hi hbi1
      have hsi : sumN b (i + 1) = i + 1 := hsum_ones (i + 1) (by omega) hall
      have hle_sum : ∀ m, i + 1 ≤ m → sumN b (i + 1) ≤ sumN b m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases h' : i + 1 = m + 1
          · rw [h']; exact Nat.le_refl _
          · change sumN b (i + 1) ≤ sumN b m + b m
            have hle' := ih (by omega)
            omega
      have := hle_sum cap (by omega)
      rw [hsi, h.total] at this
      omega
    · intro hilt
      rcases h.bits i hi with h0 | h1
      · have hzs : ∀ k, i ≤ k → k < cap → b k = 0 := fun k h1 h2 => hzero_up i k h1 h2 h0
        have hsc := hsum_zeros i cap (by omega) (Nat.le_refl cap) hzs
        have hle_i : ∀ m ≤ cap, sumN b m ≤ m := by
          intro m hm
          induction m with
          | zero => simp [sumN]
          | succ m ih => simp only [sumN]; have := h.bits m (by omega); have := ih (by omega); omega
        have := hle_i i (by omega)
        rw [h.total] at hsc
        omega
      · exact h1
  refine ⟨h1_iff, ?_⟩
  rcases h.bits i hi with h0 | h1
  · constructor
    · intro _
      apply Classical.byContradiction
      intro hlt
      have := h1_iff.mpr (by omega)
      omega
    · intro _; exact h0
  · constructor
    · intro h0'; omega
    · intro hge
      have := h1_iff.mp h1
      omega

-- Running-digest fold over `cap` slots with conditional `select_digest(b_i, compress(d_i, H(slot_i)), d_i)`.
def runningDigestStep (compress : (Nat → Nat) → (Nat → Nat) → (Nat → Nat))
    (leafHash : List Nat → (Nat → Nat))
    (d : Nat → Nat) (slot : List Nat) : Nat → Nat :=
  compress d (leafHash slot)

def nativeRunningDigest (compress : (Nat → Nat) → (Nat → Nat) → (Nat → Nat))
    (leafHash : List Nat → (Nat → Nat))
    (d0 : Nat → Nat) : List (List Nat) → (Nat → Nat)
  | [] => d0
  | s :: rest => nativeRunningDigest compress leafHash (runningDigestStep compress leafHash d0 s) rest

def circuitRunningDigest (compress : (Nat → Nat) → (Nat → Nat) → (Nat → Nat))
    (leafHash : List Nat → (Nat → Nat))
    (b : Nat → Nat) (slots : Nat → List Nat) (d0 : Nat → Nat) : Nat → (Nat → Nat)
  | 0 => d0
  | k + 1 =>
    let prev := circuitRunningDigest compress leafHash b slots d0 k
    if b k = 1 then runningDigestStep compress leafHash prev (slots k) else prev

def slotsPrefix (slots : Nat → List Nat) : Nat → List (List Nat)
  | 0 => []
  | k + 1 => slotsPrefix slots k ++ [slots k]

private theorem nativeRunningDigest_append (compress : (Nat → Nat) → (Nat → Nat) → (Nat → Nat))
    (leafHash : List Nat → (Nat → Nat)) (d0 : Nat → Nat) (xs ys : List (List Nat)) :
    nativeRunningDigest compress leafHash d0 (xs ++ ys) =
      nativeRunningDigest compress leafHash (nativeRunningDigest compress leafHash d0 xs) ys := by
  induction xs generalizing d0 with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem running_digest_fold_sound
    (compress : (Nat → Nat) → (Nat → Nat) → (Nat → Nat))
    (leafHash : List Nat → (Nat → Nat))
    {b : Nat → Nat} {slots : Nat → List Nat} {d0 : Nat → Nat} {cap count : Nat}
    (hact : ActiveBitsSat b cap count) :
    circuitRunningDigest compress leafHash b slots d0 cap =
      nativeRunningDigest compress leafHash d0 (slotsPrefix slots count) := by
  obtain ⟨hle, hiff⟩ := active_bits_prefix hact
  have hstep : ∀ k ≤ cap,
      circuitRunningDigest compress leafHash b slots d0 k =
        nativeRunningDigest compress leafHash d0 (slotsPrefix slots (min k count)) := by
    intro k hk
    induction k with
    | zero => simp [circuitRunningDigest, slotsPrefix, nativeRunningDigest]
    | succ k ih =>
      have hk_lt : k < cap := by omega
      simp only [circuitRunningDigest, ih (by omega)]
      by_cases hkc : k < count
      · have hb1 : b k = 1 := (hiff k hk_lt).1.mpr hkc
        simp only [hb1, ↓reduceIte, show min k count = k by omega, show min (k + 1) count = k + 1 by omega]
        rw [slotsPrefix, nativeRunningDigest_append]
        rfl
      · have hb0 : b k = 0 := (hiff k hk_lt).2.mpr (by omega)
        simp only [hb0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
                   show min k count = count by omega, show min (k + 1) count = count by omega]
  have hcap := hstep cap (Nat.le_refl cap)
  rwa [show min cap count = count by omega] at hcap

-- Multi-layer composition theorem (Root over Batches, Shrink over Root).
structure LayerClaim (compress : (Nat → Nat) → (Nat → Nat) → (Nat → Nat))
    (leafHash : List Nat → (Nat → Nat)) where
  binding : List Nat
  startDigest : Nat → Nat
  endDigest : Nat → Nat
  count : Nat
  items : List (List Nat)
  lenEq : items.length = count
  digestEq : endDigest = nativeRunningDigest compress leafHash startDigest items

theorem recursive_chain_sound
    {compress : (Nat → Nat) → (Nat → Nat) → (Nat → Nat)}
    {leafHash : List Nat → (Nat → Nat)}
    {c₁ c₂ : LayerClaim compress leafHash}
    (hbind : c₁.binding = c₂.binding)
    (hlink : c₁.endDigest = c₂.startDigest) :
    c₂.endDigest = nativeRunningDigest compress leafHash c₁.startDigest (c₁.items ++ c₂.items) ∧
    (c₁.items ++ c₂.items).length = c₁.count + c₂.count ∧
    c₁.binding = c₂.binding := by
  refine ⟨?_, ?_, hbind⟩
  · rw [nativeRunningDigest_append, ← c₁.digestEq, hlink, ← c₂.digestEq]
  · rw [List.length_append, c₁.lenEq, c₂.lenEq]

-- LogUp wire-bus soundness across the 5 layer tables (`Wires`, `Arith`, `Perm`, `Bits`, `Pack`).
-- Every bus entry is a pair `(wireId, value)` where `value : Fin 8 → Nat` (an EF8 element).
-- The wire table emits `(id, wireVal id)` with negative multiplicity `-readCount(id)`.
-- Consumer tables (`Arith`, `Perm`, `Bits`, `Pack`) emit `(id, readVal)` with multiplicity `+1`
-- when enabled. If the LogUp multiset bus balances (net multiplicity = 0 for every `(id, val)`),
-- then every consumer read of `(id, readVal)` MUST match `wireVal id`!
abbrev BusTuple := Nat × List Nat

def netMultiplicity (provided : List (BusTuple × Nat)) (reads : List BusTuple) (t : BusTuple) : Int :=
  (reads.count t : Int) -
    (provided.foldl (fun acc p => if p.1 == t then acc + (p.2 : Int) else acc) 0)

theorem logup_wire_bus_sound
    {wireVal : Nat → List Nat} {readCount : Nat → Nat} {numWires : Nat}
    {reads : List BusTuple}
    (hbal : ∀ t : BusTuple,
      netMultiplicity ((List.range numWires).map (fun id => ((id, wireVal id), readCount id))) reads t = 0) :
    ∀ t ∈ reads, t.1 < numWires ∧ t.2 = wireVal t.1 := by
  -- Helper: folding `provided` over distinct wire IDs gives `0` whenever `t` is not in the provided list.
  have hfold_zero : ∀ (xs : List (BusTuple × Nat)) (t : BusTuple) (acc : Int),
      (∀ p ∈ xs, p.1 ≠ t) →
      xs.foldl (fun a p => if p.1 == t then a + (p.2 : Int) else a) acc = acc := by
    intro xs t acc hne
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons]
      have hx : (x.1 == t) = false := beq_false_of_ne (hne x (List.mem_cons_self ..))
      rw [hx]
      exact ih acc (fun p hp => hne p (List.mem_cons_of_mem x hp))
  intro t ht
  apply Classical.byContradiction
  intro hbad
  have hne : ∀ p ∈ (List.range numWires).map (fun id => ((id, wireVal id), readCount id)), p.1 ≠ t := by
    intro p hp heq
    rw [List.mem_map] at hp
    obtain ⟨id, hid, rfl⟩ := hp
    rw [List.mem_range] at hid
    have h1 : t.1 = id := (congrArg Prod.fst heq).symm
    have h2 : t.2 = wireVal id := (congrArg Prod.snd heq).symm
    exact hbad ⟨by omega, by rw [h1, h2]⟩
  have hz := hbal t
  unfold netMultiplicity at hz
  rw [hfold_zero _ t 0 hne, Int.sub_zero] at hz
  have hpos : 0 < reads.count t := List.count_pos_iff.mpr ht
  omega

end Ghost.Circuits

#print axioms Ghost.Circuits.poseidon2_geometry_exact
#print axioms Ghost.Circuits.fPow7_eq_pow
#print axioms Ghost.Circuits.sbox7_decomp_sound
#print axioms Ghost.Circuits.mat4Fast_eq_mat4Lane
#print axioms Ghost.Circuits.poseidon2_air_sound
#print axioms Ghost.Circuits.poseidon2_air_complete
#print axioms Ghost.Circuits.perm_swap_sound
#print axioms Ghost.Circuits.layerTag_injective
#print axioms Ghost.Circuits.active_bits_prefix
#print axioms Ghost.Circuits.running_digest_fold_sound
#print axioms Ghost.Circuits.recursive_chain_sound
#print axioms Ghost.Circuits.logup_wire_bus_sound
