/- Univariate polynomials over a field F and the DEEP quotient (polynomial
   remainder/factor) theorem: eval f ζ = y iff there exists a unique quotient q
   with deg(q) < deg(f) such that f(X) - y = (X - ζ) * q(X), plus the exact
   out-of-domain opening evaluation formula matching proofs/src/layers/pcs.rs. -/
import BabyBearExt8

namespace Ghost.StarkMath

/-! ### Generic Field Typeclass (instantiated for BB and EF8) -/

class StarkField (F : Type) extends Add F, Sub F, Neg F, Mul F, Zero F, One F where
  inv : F → F
  add_comm : ∀ a b : F, a + b = b + a
  add_assoc : ∀ a b c : F, a + b + c = a + (b + c)
  zero_add : ∀ a : F, 0 + a = a
  add_neg_cancel : ∀ a : F, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : F, a - b = a + (-b)
  mul_comm : ∀ a b : F, a * b = b * a
  mul_assoc : ∀ a b c : F, a * b * c = a * (b * c)
  one_mul : ∀ a : F, 1 * a = a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  one_ne_zero : (1 : F) ≠ 0
  two_ne_zero : (1 : F) + 1 ≠ 0
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * inv a = 1

namespace StarkField

variable {F : Type} [StarkField F]

theorem add_zero (a : F) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem mul_one (a : F) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  calc b = (-a + a) + b := by rw [add_comm (-a) a, add_neg_cancel, zero_add]
    _ = -a + (a + b) := add_assoc _ _ _
    _ = -a + (a + c) := by rw [h]
    _ = (-a + a) + c := (add_assoc _ _ _).symm
    _ = c := by rw [add_comm (-a) a, add_neg_cancel, zero_add]

theorem neg_zero : -(0 : F) = 0 := by
  apply add_left_cancel (a := (0 : F))
  rw [add_neg_cancel, zero_add]

theorem neg_neg (a : F) : -(-a) = a := by
  apply add_left_cancel (a := -a)
  rw [add_neg_cancel, add_comm (-a) a, add_neg_cancel]

theorem neg_add (a b : F) : -(a + b) = -a + -b := by
  apply add_left_cancel (a := a + b)
  rw [add_neg_cancel]
  symm
  calc a + b + (-a + -b) = a + (b + (-a + -b)) := add_assoc _ _ _
    _ = a + ((-a + -b) + b) := by rw [add_comm b]
    _ = a + (-a + (-b + b)) := by rw [add_assoc]
    _ = a + (-a + 0) := by rw [add_comm (-b) b, add_neg_cancel]
    _ = 0 := by rw [add_zero, add_neg_cancel]

theorem mul_zero (a : F) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← left_distrib, zero_add, add_zero]

theorem zero_mul (a : F) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : F) : a * (-b) = -(a * b) := by
  apply add_left_cancel (a := a * b)
  rw [add_neg_cancel, ← left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (a b : F) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem sub_self (a : F) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem sub_zero (a : F) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : F) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem sub_add_cancel (a b : F) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, add_comm (-b) b, add_neg_cancel, add_zero]

theorem add_sub_cancel (a b : F) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem eq_of_sub_eq_zero {a b : F} (h : a - b = 0) : a = b := by
  calc a = (a - b) + b := (sub_add_cancel a b).symm
    _ = b := by rw [h, zero_add]

theorem neg_sub (a b : F) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem mul_sub (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : F) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem inv_mul_cancel (a : F) (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm]; exact mul_inv_cancel a ha

end StarkField

instance : StarkField BB where
  inv := BB.inv
  add_comm := BB.add_comm
  add_assoc := BB.add_assoc
  zero_add := BB.zero_add
  add_neg_cancel := BB.add_neg_cancel
  sub_eq_add_neg := BB.sub_eq_add_neg
  mul_comm := BB.mul_comm
  mul_assoc := BB.mul_assoc
  one_mul := BB.one_mul
  left_distrib := BB.left_distrib
  one_ne_zero := BB.one_ne_zero
  two_ne_zero := BB.two_ne_zero
  mul_inv_cancel := BB.mul_inv_cancel

instance : StarkField EF8 where
  inv := EF8.inv
  add_comm := EF8.add_comm
  add_assoc := EF8.add_assoc
  zero_add := EF8.zero_add
  add_neg_cancel := EF8.add_neg_cancel
  sub_eq_add_neg := EF8.sub_eq_add_neg
  mul_comm := EF8.mul_comm
  mul_assoc := EF8.mul_assoc
  one_mul := EF8.one_mul
  left_distrib := EF8.left_distrib
  one_ne_zero := EF8.one_ne_zero
  two_ne_zero := EF8.two_ne_zero
  mul_inv_cancel := EF8.mul_inv_cancel

/-! ### Univariate Polynomial Algebra -/

abbrev Poly (F : Type) := List F

namespace Poly

variable {F : Type} [StarkField F]

def coeff : Poly F → Nat → F
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, i + 1 => coeff cs i

/-- Extensional polynomial equality (insensitive to trailing zeros). -/
def PolyEq (p q : Poly F) : Prop :=
  ∀ i : Nat, coeff p i = coeff q i

/-- True mathematical degree bound: deg(p) < d (all coefficients at index ≥ d vanish). -/
def DegLt (p : Poly F) (d : Nat) : Prop :=
  ∀ i : Nat, d ≤ i → coeff p i = 0

/-- Horner evaluation p(x). -/
def eval : Poly F → F → F
  | [], _ => 0
  | c :: cs, x => c + x * eval cs x

def polyAdd : Poly F → Poly F → Poly F
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

def polyNeg (p : Poly F) : Poly F :=
  p.map (fun c => -c)

def polySub (p q : Poly F) : Poly F :=
  polyAdd p (polyNeg q)

def scale (s : F) (p : Poly F) : Poly F :=
  p.map (fun c => s * c)

def polyMul : Poly F → Poly F → Poly F
  | [], _ => []
  | a :: as, q => polyAdd (scale a q) (0 :: polyMul as q)

theorem coeff_eq_zero_of_ge : ∀ (p : Poly F) (i : Nat), p.length ≤ i → coeff p i = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: cs, i + 1, h => coeff_eq_zero_of_ge cs i (by simp at h; omega)

theorem degLt_of_length_le {p : Poly F} {d : Nat} (h : p.length ≤ d) : DegLt p d :=
  fun i hi => coeff_eq_zero_of_ge p i (Nat.le_trans h hi)

theorem degLt_mono {p : Poly F} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) (h : DegLt p d₁) : DegLt p d₂ :=
  fun i hi => h i (Nat.le_trans hle hi)

theorem polyAdd_length : ∀ (p q : Poly F), (polyAdd p q).length = max p.length q.length
  | [], q => by simp [polyAdd]
  | a :: as, [] => by simp [polyAdd]
  | a :: as, b :: bs => by
    simp only [polyAdd, List.length_cons, polyAdd_length as bs]
    omega

theorem scale_length (s : F) (p : Poly F) : (scale s p).length = p.length :=
  List.length_map _

theorem coeff_polyAdd : ∀ (p q : Poly F) (i : Nat),
    coeff (polyAdd p q) i = coeff p i + coeff q i
  | [], q, i => by simp only [polyAdd, coeff, StarkField.zero_add]
  | a :: as, [], i => by simp only [polyAdd, coeff, StarkField.add_zero]
  | a :: as, b :: bs, 0 => rfl
  | a :: as, b :: bs, i + 1 => coeff_polyAdd as bs i

theorem coeff_polyNeg : ∀ (p : Poly F) (i : Nat), coeff (polyNeg p) i = -(coeff p i)
  | [], _ => (StarkField.neg_zero).symm
  | _ :: _, 0 => rfl
  | _ :: cs, i + 1 => coeff_polyNeg cs i

theorem coeff_polySub (p q : Poly F) (i : Nat) :
    coeff (polySub p q) i = coeff p i - coeff q i := by
  rw [polySub, coeff_polyAdd, coeff_polyNeg, StarkField.sub_eq_add_neg]

theorem coeff_scale : ∀ (s : F) (p : Poly F) (i : Nat), coeff (scale s p) i = s * coeff p i
  | s, [], _ => (StarkField.mul_zero s).symm
  | _, _ :: _, 0 => rfl
  | s, _ :: cs, i + 1 => coeff_scale s cs i

theorem eval_zero_of_degLt_zero : ∀ (p : Poly F), DegLt p 0 → ∀ x, eval p x = 0
  | [], _, _ => rfl
  | c :: cs, h, x => by
    have hc : c = 0 := h 0 (Nat.zero_le 0)
    have hcs : DegLt cs 0 := fun i _ => h (i + 1) (Nat.zero_le _)
    simp only [eval, hc, eval_zero_of_degLt_zero cs hcs x, StarkField.mul_zero, StarkField.zero_add]

theorem eval_of_polyEq : ∀ (p q : Poly F), PolyEq p q → ∀ x, eval p x = eval q x
  | [], q, h, x =>
    (eval_zero_of_degLt_zero q (fun i _ => (h i).symm) x).symm
  | a :: as, [], h, x =>
    eval_zero_of_degLt_zero (a :: as) (fun i _ => h i) x
  | a :: as, b :: bs, h, x => by
    have hab : a = b := h 0
    have hbs : PolyEq as bs := fun i => h (i + 1)
    simp only [eval, hab, eval_of_polyEq as bs hbs x]

theorem eval_polyAdd : ∀ (p q : Poly F) (x : F), eval (polyAdd p q) x = eval p x + eval q x
  | [], q, x => by simp only [polyAdd, eval, StarkField.zero_add]
  | a :: as, [], x => by simp only [polyAdd, eval, StarkField.add_zero]
  | a :: as, b :: bs, x => by
    simp only [polyAdd, eval, eval_polyAdd as bs x, StarkField.left_distrib]
    rw [StarkField.add_assoc, StarkField.add_assoc]
    congr 1
    rw [← StarkField.add_assoc b, StarkField.add_comm b (x * eval as x), StarkField.add_assoc]

theorem eval_polyNeg : ∀ (p : Poly F) (x : F), eval (polyNeg p) x = -(eval p x)
  | [], _ => (StarkField.neg_zero).symm
  | c :: cs, x => by
    simp only [polyNeg, List.map_cons, eval]
    change -c + x * eval (polyNeg cs) x = -(c + x * eval cs x)
    rw [eval_polyNeg cs x, StarkField.mul_neg, StarkField.neg_add]

theorem eval_polySub (p q : Poly F) (x : F) : eval (polySub p q) x = eval p x - eval q x := by
  rw [polySub, eval_polyAdd, eval_polyNeg, StarkField.sub_eq_add_neg]

theorem eval_scale : ∀ (s : F) (p : Poly F) (x : F), eval (scale s p) x = s * eval p x
  | s, [], _ => (StarkField.mul_zero s).symm
  | s, c :: cs, x => by
    simp only [scale, List.map_cons, eval]
    change s * c + x * eval (scale s cs) x = s * (c + x * eval cs x)
    rw [eval_scale s cs x, StarkField.left_distrib, ← StarkField.mul_assoc,
      StarkField.mul_comm x s, StarkField.mul_assoc]

theorem eval_polyMul : ∀ (p q : Poly F) (x : F), eval (polyMul p q) x = eval p x * eval q x
  | [], q, x => by simp only [polyMul, eval, StarkField.zero_mul]
  | a :: as, q, x => by
    simp only [polyMul, eval_polyAdd, eval_scale, eval, StarkField.zero_add]
    rw [eval_polyMul as q x, StarkField.right_distrib, StarkField.mul_assoc]

/-! ### DEEP Quotient Theorem (Polynomial Remainder & Factor Theorem) -/

/-- The linear factor (X - ζ). -/
def linearFactor (ζ : F) : Poly F := [-ζ, 1]

/-- Exact Horner/Ruffini synthetic division quotient of f(X) - f(ζ) by (X - ζ). -/
def divLinear : Poly F → F → Poly F
  | [], _ => []
  | [_], _ => []
  | _ :: c1 :: cs, ζ => eval (c1 :: cs) ζ :: divLinear (c1 :: cs) ζ

theorem divLinear_length : ∀ (f : Poly F) (ζ : F), (divLinear f ζ).length = f.length - 1
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: c1 :: cs, ζ => by
    simp only [divLinear, List.length_cons, divLinear_length (c1 :: cs) ζ]
    omega

theorem divLinear_length_lt {f : Poly F} (hf : f ≠ []) (ζ : F) :
    (divLinear f ζ).length < f.length := by
  rw [divLinear_length]
  cases f with
  | nil => exact False.elim (hf rfl)
  | cons _ _ => simp

theorem divLinear_degLt : ∀ (f : Poly F) (ζ : F) (d : Nat),
    DegLt f (d + 1) → DegLt (divLinear f ζ) d
  | [], _, _, _, _, _ => rfl
  | [_], _, _, _, _, _ => rfl
  | _ :: c1 :: cs, ζ, 0, hdeg, i, _ => by
    have hcs0 : DegLt (c1 :: cs) 0 := fun k _ => hdeg (k + 1) (by omega)
    cases i with
    | zero => exact eval_zero_of_degLt_zero (c1 :: cs) hcs0 ζ
    | succ j =>
      exact divLinear_degLt (c1 :: cs) ζ 0 (degLt_mono (by omega) hcs0) j (by omega)
  | _ :: c1 :: cs, ζ, d + 1, hdeg, i, hi => by
    cases i with
    | zero => omega
    | succ j =>
      have hcs : DegLt (c1 :: cs) (d + 1) := fun k hk => hdeg (k + 1) (by omega)
      exact divLinear_degLt (c1 :: cs) ζ d hcs j (by omega)

theorem coeff_mul_linear_zero (ζ : F) (q : Poly F) :
    coeff (polyMul (linearFactor ζ) q) 0 = (-ζ) * coeff q 0 := by
  simp only [linearFactor, polyMul, coeff_polyAdd, coeff_scale, coeff, StarkField.add_zero]

private theorem coeff_zero_singleton (i : Nat) : coeff ([0] : Poly F) i = 0 := by
  cases i <;> rfl

theorem coeff_mul_linear_succ (ζ : F) (q : Poly F) (i : Nat) :
    coeff (polyMul (linearFactor ζ) q) (i + 1) = (-ζ) * coeff q (i + 1) + coeff q i := by
  simp only [linearFactor, polyMul, coeff_polyAdd, coeff_scale, coeff,
    StarkField.one_mul, coeff_zero_singleton, StarkField.add_zero]

theorem poly_remainder : ∀ (f : Poly F) (ζ : F),
    PolyEq (polySub f [eval f ζ]) (polyMul (linearFactor ζ) (divLinear f ζ))
  | [], ζ => fun i => by
    simp only [divLinear, eval, polySub, polyNeg, List.map_cons, List.map_nil,
      polyAdd, polyMul, linearFactor, scale, StarkField.neg_zero]
    cases i with
    | zero => rfl
    | succ j => cases j <;> rfl
  | [c0], ζ => fun i => by
    cases i with
    | zero =>
      simp only [divLinear, eval, polySub, polyNeg, List.map_cons, List.map_nil,
        polyAdd, polyMul, linearFactor, coeff, scale, StarkField.mul_zero, StarkField.add_zero,
        StarkField.add_neg_cancel]
    | succ j =>
      simp only [divLinear, eval, polySub, polyNeg, List.map_cons, List.map_nil,
        polyAdd, polyMul, linearFactor, coeff, scale]
      cases j <;> rfl
  | c0 :: c1 :: cs, ζ => by
    have ih := poly_remainder (c1 :: cs) ζ
    intro i
    cases i with
    | zero =>
      rw [coeff_polySub, coeff_mul_linear_zero]
      simp only [divLinear, eval, coeff]
      rw [StarkField.sub_eq_add_neg, StarkField.neg_add, ← StarkField.add_assoc,
        StarkField.add_neg_cancel, StarkField.zero_add, StarkField.neg_mul]
    | succ j =>
      rw [coeff_polySub, coeff_mul_linear_succ]
      change coeff (c1 :: cs) j - (0 : F) =
        (-ζ) * coeff (divLinear (c1 :: cs) ζ) j + coeff (eval (c1 :: cs) ζ :: divLinear (c1 :: cs) ζ) j
      rw [StarkField.sub_zero]
      cases j with
      | zero =>
        have h0 := ih 0
        rw [coeff_polySub, coeff_mul_linear_zero] at h0
        simp only [coeff] at h0 ⊢
        rw [← h0, StarkField.sub_add_cancel]
      | succ k =>
        have hk := ih (k + 1)
        rw [coeff_polySub, coeff_mul_linear_succ] at hk
        simp only [coeff, StarkField.sub_zero] at hk ⊢
        exact hk

/-- DEEP Quotient Theorem (structural degree bound):
    for any nonempty polynomial f, eval f ζ = y iff there exists a quotient q
    with q.length < f.length such that f(X) - y = (X - ζ) * q(X). -/
theorem deep_quotient_iff (f : Poly F) (ζ y : F) (hf : f ≠ []) :
    eval f ζ = y ↔
    ∃ q : Poly F, q.length < f.length ∧ PolyEq (polySub f [y]) (polyMul (linearFactor ζ) q) := by
  constructor
  · intro hev
    refine ⟨divLinear f ζ, divLinear_length_lt hf ζ, ?_⟩
    rw [← hev]
    exact poly_remainder f ζ
  · rintro ⟨q, _, hEq⟩
    have hv := eval_of_polyEq _ _ hEq ζ
    rw [eval_polySub, eval_polyMul] at hv
    simp only [linearFactor, eval, StarkField.mul_zero, StarkField.add_zero, StarkField.mul_one] at hv
    rw [StarkField.add_comm (-ζ) ζ, StarkField.add_neg_cancel, StarkField.zero_mul] at hv
    exact StarkField.eq_of_sub_eq_zero hv

/-- DEEP Quotient Theorem (trailing-zero-invariant degree bound):
    if deg(f) < d + 1, then eval f ζ = y iff there exists q with deg(q) < d
    such that f(X) - y = (X - ζ) * q(X). -/
theorem deep_quotient_deg_iff (f : Poly F) (ζ y : F) (d : Nat) (hdeg : DegLt f (d + 1)) :
    eval f ζ = y ↔
    ∃ q : Poly F, DegLt q d ∧ PolyEq (polySub f [y]) (polyMul (linearFactor ζ) q) := by
  constructor
  · intro hev
    refine ⟨divLinear f ζ, divLinear_degLt f ζ d hdeg, ?_⟩
    rw [← hev]
    exact poly_remainder f ζ
  · rintro ⟨q, _, hEq⟩
    have hv := eval_of_polyEq _ _ hEq ζ
    rw [eval_polySub, eval_polyMul] at hv
    simp only [linearFactor, eval, StarkField.mul_zero, StarkField.add_zero, StarkField.mul_one] at hv
    rw [StarkField.add_comm (-ζ) ζ, StarkField.add_neg_cancel, StarkField.zero_mul] at hv
    exact StarkField.eq_of_sub_eq_zero hv

/-- Uniqueness of the DEEP quotient polynomial (works for all ζ, including ζ = 0). -/
theorem deep_quotient_unique {ζ : F} {q₁ q₂ : Poly F}
    (h : PolyEq (polyMul (linearFactor ζ) q₁) (polyMul (linearFactor ζ) q₂)) :
    PolyEq q₁ q₂ := by
  let bound := max q₁.length q₂.length
  have hdown : ∀ k, coeff q₁ (bound - k) = coeff q₂ (bound - k) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.sub_zero,
        coeff_eq_zero_of_ge q₁ bound (Nat.le_max_left _ _),
        coeff_eq_zero_of_ge q₂ bound (Nat.le_max_right _ _)]
    | succ k ih =>
      by_cases hk : k < bound
      · have hsucc : bound - (k + 1) + 1 = bound - k := by omega
        have heq := h (bound - (k + 1) + 1)
        rw [coeff_mul_linear_succ, coeff_mul_linear_succ, hsucc, ih] at heq
        exact StarkField.add_left_cancel heq
      · have h0 : bound - (k + 1) = 0 := by omega
        have h0' : bound - k = 0 := by omega
        rw [h0, ← h0']
        exact ih
  intro i
  by_cases hi : i ≤ bound
  · have heq : bound - (bound - i) = i := by omega
    rw [← heq]
    exact hdown (bound - i)
  · have hge : bound ≤ i := by omega
    rw [coeff_eq_zero_of_ge q₁ i (Nat.le_trans (Nat.le_max_left q₁.length q₂.length) hge),
        coeff_eq_zero_of_ge q₂ i (Nat.le_trans (Nat.le_max_right q₁.length q₂.length) hge)]

/-- Pointwise DEEP quotient identity (multiplication-cleared, for all x). -/
theorem deep_quotient_eval (f q : Poly F) (ζ y x : F)
    (h : PolyEq (polySub f [y]) (polyMul (linearFactor ζ) q)) :
    (x - ζ) * eval q x = eval f x - y := by
  have hv := eval_of_polyEq _ _ h x
  rw [eval_polySub, eval_polyMul] at hv
  simp only [linearFactor, eval, StarkField.mul_zero, StarkField.add_zero, StarkField.mul_one] at hv
  rw [StarkField.add_comm (-ζ) x, ← StarkField.sub_eq_add_neg] at hv
  exact hv.symm

/-- Exact DEEP quotient evaluation at any domain point x ≠ ζ, matching the
    sign convention `(sum_at_z - sum_at_x) * inv (z - x)` in proofs/src/layers/pcs.rs. -/
theorem deep_quotient_eval_div (f q : Poly F) (ζ y x : F)
    (h : PolyEq (polySub f [y]) (polyMul (linearFactor ζ) q)) (hne : ζ - x ≠ 0) :
    eval q x = (y - eval f x) * StarkField.inv (ζ - x) := by
  have hm := deep_quotient_eval f q ζ y x h
  have hneg : (ζ - x) * eval q x = y - eval f x := by
    rw [← StarkField.neg_sub x ζ, StarkField.neg_mul, hm, StarkField.neg_sub]
  calc eval q x = (StarkField.inv (ζ - x) * (ζ - x)) * eval q x := by
          rw [StarkField.inv_mul_cancel (ζ - x) hne, StarkField.one_mul]
    _ = StarkField.inv (ζ - x) * ((ζ - x) * eval q x) := StarkField.mul_assoc _ _ _
    _ = StarkField.inv (ζ - x) * (y - eval f x) := by rw [hneg]
    _ = (y - eval f x) * StarkField.inv (ζ - x) := StarkField.mul_comm _ _

end Poly

#print axioms Poly.eval_polyAdd
#print axioms Poly.eval_polySub
#print axioms Poly.eval_scale
#print axioms Poly.eval_polyMul
#print axioms Poly.eval_of_polyEq
#print axioms Poly.divLinear_length
#print axioms Poly.divLinear_degLt
#print axioms Poly.poly_remainder
#print axioms Poly.deep_quotient_iff
#print axioms Poly.deep_quotient_deg_iff
#print axioms Poly.deep_quotient_unique
#print axioms Poly.deep_quotient_eval
#print axioms Poly.deep_quotient_eval_div

end Ghost.StarkMath
