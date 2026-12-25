/- Arity-2 FRI folding theorem: even/odd polynomial split, exact folding
   identity (both multiplication-cleared for all x and exact division form
   matching proofs/src/layers/pcs.rs), low-degree preservation, and multi-round
   induction down to a constant final polynomial (log_final_poly_len = 0). -/
import PolyDeep

namespace Ghost.StarkMath

namespace Fri

open Poly

variable {F : Type} [StarkField F]

/-- Even-indexed coefficients: f_even(Y) = ∑ c_{2i} Y^i. -/
def evenPart : Poly F → Poly F
  | [] => []
  | [c] => [c]
  | c0 :: _ :: rest => c0 :: evenPart rest

/-- Odd-indexed coefficients: f_odd(Y) = ∑ c_{2i+1} Y^i. -/
def oddPart : Poly F → Poly F
  | [] => []
  | [_] => []
  | _ :: c1 :: rest => c1 :: oddPart rest

/-- Arity-2 FRI folding: fold(f, β) = f_even + β * f_odd. -/
def fold (f : Poly F) (β : F) : Poly F :=
  polyAdd (evenPart f) (scale β (oddPart f))

/-- Multi-round arity-2 FRI folding over a sequence of challenges βs. -/
def foldRounds (f : Poly F) : List F → Poly F
  | [] => f
  | β :: βs => foldRounds (fold f β) βs

omit [StarkField F] in
theorem evenPart_length : ∀ (f : Poly F), (evenPart f).length = (f.length + 1) / 2
  | [] => by simp [evenPart]
  | [_] => by simp [evenPart]
  | _ :: _ :: rest => by
    simp only [evenPart, List.length_cons, evenPart_length rest]
    omega

omit [StarkField F] in
theorem oddPart_length : ∀ (f : Poly F), (oddPart f).length = f.length / 2
  | [] => by simp [oddPart]
  | [_] => by simp [oddPart]
  | _ :: _ :: rest => by
    simp only [oddPart, List.length_cons, oddPart_length rest]
    omega

theorem coeff_evenPart : ∀ (f : Poly F) (i : Nat), coeff (evenPart f) i = coeff f (2 * i)
  | [], _ => rfl
  | [c], 0 => rfl
  | [_], _ + 1 => rfl
  | c0 :: _ :: _, 0 => rfl
  | _ :: _ :: rest, i + 1 => by
    simp only [evenPart, coeff]
    have heq : 2 * (i + 1) = 2 * i + 2 := by omega
    rw [heq]
    exact coeff_evenPart rest i

theorem coeff_oddPart : ∀ (f : Poly F) (i : Nat), coeff (oddPart f) i = coeff f (2 * i + 1)
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: c1 :: _, 0 => rfl
  | _ :: _ :: rest, i + 1 => by
    simp only [oddPart, coeff]
    have heq : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
    rw [heq]
    exact coeff_oddPart rest i

/-- Exact even/odd polynomial decomposition: f(x) = f_even(x^2) + x * f_odd(x^2). -/
theorem eval_even_odd : ∀ (f : Poly F) (x : F),
    eval f x = eval (evenPart f) (x * x) + x * eval (oddPart f) (x * x)
  | [], x => by
    simp only [evenPart, oddPart, eval, StarkField.mul_zero, StarkField.add_zero]
  | [c], x => by
    simp only [evenPart, oddPart, eval, StarkField.mul_zero, StarkField.add_zero]
  | c0 :: c1 :: rest, x => by
    simp only [evenPart, oddPart, eval]
    rw [eval_even_odd rest x, StarkField.left_distrib, StarkField.left_distrib,
      StarkField.left_distrib, ← StarkField.mul_assoc x x (eval (evenPart rest) (x * x)),
      ← StarkField.mul_assoc x x (x * eval (oddPart rest) (x * x))]
    have hrearr :
        x * x * (x * eval (oddPart rest) (x * x)) = x * (x * x * eval (oddPart rest) (x * x)) := by
      rw [← StarkField.mul_assoc, StarkField.mul_comm (x * x) x, StarkField.mul_assoc,
        StarkField.mul_assoc]
    rw [hrearr, StarkField.left_distrib]
    let A := x * c1
    let B := x * x * eval (evenPart rest) (x * x)
    let C := x * (x * x * eval (oddPart rest) (x * x))
    change c0 + (A + (B + C)) = (c0 + B) + (A + C)
    rw [← StarkField.add_assoc A B C, StarkField.add_comm A B,
      StarkField.add_assoc B A C, ← StarkField.add_assoc c0 B (A + C)]

theorem eval_neg_even_odd (f : Poly F) (x : F) :
    eval f (-x) = eval (evenPart f) (x * x) - x * eval (oddPart f) (x * x) := by
  have hsq : (-x) * (-x) = x * x := by
    rw [StarkField.neg_mul, StarkField.mul_neg, StarkField.neg_neg]
  rw [eval_even_odd f (-x), hsq, StarkField.neg_mul, ← StarkField.sub_eq_add_neg]

theorem eval_add_neg_eq_two_even (f : Poly F) (x : F) :
    eval f x + eval f (-x) = ((1 : F) + 1) * eval (evenPart f) (x * x) := by
  rw [eval_even_odd f x, eval_neg_even_odd f x]
  let E := eval (evenPart f) (x * x)
  let O := x * eval (oddPart f) (x * x)
  change (E + O) + (E - O) = ((1 : F) + 1) * E
  rw [StarkField.sub_eq_add_neg, StarkField.add_assoc,
    ← StarkField.add_assoc O E (-O), StarkField.add_comm O E,
    StarkField.add_assoc E O (-O), StarkField.add_neg_cancel, StarkField.add_zero,
    StarkField.right_distrib, StarkField.one_mul]

theorem eval_sub_neg_eq_two_odd (f : Poly F) (x : F) :
    eval f x - eval f (-x) = ((1 : F) + 1) * (x * eval (oddPart f) (x * x)) := by
  rw [eval_even_odd f x, eval_neg_even_odd f x]
  let E := eval (evenPart f) (x * x)
  let O := x * eval (oddPart f) (x * x)
  change (E + O) - (E - O) = ((1 : F) + 1) * O
  rw [StarkField.sub_eq_add_neg, StarkField.sub_eq_add_neg, StarkField.neg_add,
    StarkField.neg_neg, StarkField.add_assoc, ← StarkField.add_assoc O (-E) O,
    StarkField.add_comm O (-E), StarkField.add_assoc (-E) O O,
    ← StarkField.add_assoc E (-E), StarkField.add_neg_cancel, StarkField.zero_add,
    StarkField.right_distrib, StarkField.one_mul]

/-- Exact Arity-2 FRI Folding Identity (multiplication-cleared, holds for EVERY x):
    2 * x * fold(f, β)(x^2) = x * (f(x) + f(-x)) + β * (f(x) - f(-x)). -/
theorem fold_identity (f : Poly F) (β x : F) :
    ((1 : F) + 1) * x * eval (fold f β) (x * x) =
    x * (eval f x + eval f (-x)) + β * (eval f x - eval f (-x)) := by
  rw [fold, eval_polyAdd, eval_scale, eval_add_neg_eq_two_even, eval_sub_neg_eq_two_odd]
  let two : F := (1 : F) + 1
  let E := eval (evenPart f) (x * x)
  let O := eval (oddPart f) (x * x)
  change two * x * (E + β * O) = x * (two * E) + β * (two * (x * O))
  rw [StarkField.left_distrib]
  congr 1
  · rw [← StarkField.mul_assoc, StarkField.mul_comm two x, StarkField.mul_assoc]
  · calc two * x * (β * O)
        = (two * x * β) * O := (StarkField.mul_assoc _ _ _).symm
      _ = (β * (two * x)) * O := by rw [StarkField.mul_comm (two * x) β]
      _ = β * (two * (x * O)) := by rw [StarkField.mul_assoc, StarkField.mul_assoc]

/-- Exact Arity-2 FRI Folding Identity in verifier division form (matching
    `even = half * (lo + hi); next = half * ((lo - hi) * beta * s_inv) + even`
    in proofs/src/layers/pcs.rs), for every nonzero domain point x ≠ 0. -/
theorem fold_identity_div (f : Poly F) (β x : F) (hx : x ≠ 0) :
    eval (fold f β) (x * x) =
    StarkField.inv ((1 : F) + 1) * (eval f x + eval f (-x)) +
    StarkField.inv ((1 : F) + 1) * ((eval f x - eval f (-x)) * β * StarkField.inv x) := by
  let two : F := (1 : F) + 1
  have h2 : two ≠ 0 := StarkField.two_ne_zero
  have h1 := eval_add_neg_eq_two_even f x
  have h2' := eval_sub_neg_eq_two_odd f x
  have heven : StarkField.inv two * (eval f x + eval f (-x)) = eval (evenPart f) (x * x) := by
    rw [h1, ← StarkField.mul_assoc, StarkField.inv_mul_cancel two h2, StarkField.one_mul]
  have hodd : StarkField.inv two * ((eval f x - eval f (-x)) * β * StarkField.inv x) =
      β * eval (oddPart f) (x * x) := by
    rw [h2']
    calc StarkField.inv two * (two * (x * eval (oddPart f) (x * x)) * β * StarkField.inv x)
        = (StarkField.inv two * two) * ((x * eval (oddPart f) (x * x)) * β * StarkField.inv x) := by
            rw [StarkField.mul_assoc two, StarkField.mul_assoc two, ← StarkField.mul_assoc (StarkField.inv two)]
      _ = (x * eval (oddPart f) (x * x)) * β * StarkField.inv x := by
            rw [StarkField.inv_mul_cancel two h2, StarkField.one_mul]
      _ = (x * StarkField.inv x) * (β * eval (oddPart f) (x * x)) := by
            rw [StarkField.mul_assoc x, StarkField.mul_assoc x,
              StarkField.mul_comm (eval (oddPart f) (x * x) * β) (StarkField.inv x),
              ← StarkField.mul_assoc x (StarkField.inv x),
              StarkField.mul_comm (eval (oddPart f) (x * x)) β]
      _ = β * eval (oddPart f) (x * x) := by
            rw [StarkField.mul_inv_cancel x hx, StarkField.one_mul]
  rw [fold, eval_polyAdd, eval_scale, heven, hodd]

/-! ### Low-Degree Preservation & Multi-Round Induction -/

theorem fold_length (f : Poly F) (β : F) : (fold f β).length = (f.length + 1) / 2 := by
  rw [fold, polyAdd_length, scale_length, evenPart_length, oddPart_length]
  omega

/-- Structural low-degree preservation: if f.length ≤ 2 * d then (fold f β).length ≤ d. -/
theorem fold_length_le {f : Poly F} {d : Nat} (h : f.length ≤ 2 * d) (β : F) :
    (fold f β).length ≤ d := by
  rw [fold_length]; omega

/-- Trailing-zero-invariant low-degree preservation:
    if deg(f) < 2 * d then deg(fold(f, β)) < d. -/
theorem fold_degLt {f : Poly F} {d : Nat} (h : DegLt f (2 * d)) (β : F) :
    DegLt (fold f β) d := by
  intro i hi
  rw [fold, coeff_polyAdd, coeff_scale, coeff_evenPart, coeff_oddPart,
    h (2 * i) (by omega), h (2 * i + 1) (by omega), StarkField.mul_zero, StarkField.add_zero]

/-- Multi-round structural induction: after r arity-2 folding rounds starting
    from f.length ≤ 2^r, the final polynomial has length ≤ 1 (constant,
    matching log_final_poly_len = 0 in proofs/src/stark.rs). -/
theorem foldRounds_length_le : ∀ (βs : List F) (f : Poly F),
    f.length ≤ 2 ^ βs.length → (foldRounds f βs).length ≤ 1
  | [], f, h => by simpa [foldRounds] using h
  | β :: βs, f, h => by
    simp only [foldRounds, List.length_cons] at h ⊢
    have h2 : f.length ≤ 2 * 2 ^ βs.length := by
      rw [Nat.pow_succ, Nat.mul_comm] at h; exact h
    exact foldRounds_length_le βs (fold f β) (fold_length_le h2 β)

/-- Multi-round trailing-zero-invariant induction:
    if deg(f) < 2^r, after r folding rounds deg(foldRounds f βs) < 1. -/
theorem foldRounds_degLt : ∀ (βs : List F) (f : Poly F),
    DegLt f (2 ^ βs.length) → DegLt (foldRounds f βs) 1
  | [], f, h => by simpa [foldRounds] using h
  | β :: βs, f, h => by
    simp only [foldRounds, List.length_cons] at h ⊢
    have h2 : DegLt f (2 * 2 ^ βs.length) := by
      rw [Nat.pow_succ, Nat.mul_comm] at h; exact h
    exact foldRounds_degLt βs (fold f β) (fold_degLt h2 β)

/-- Any polynomial with deg(p) < 1 is constant: p(x) = coeff p 0 for all x. -/
theorem eval_const_of_degLt_one : ∀ (p : Poly F), DegLt p 1 → ∀ x, eval p x = coeff p 0
  | [], _, _ => rfl
  | c :: cs, h, x => by
    have hcs : DegLt cs 0 := fun i _ => h (i + 1) (by omega)
    simp only [eval, coeff, eval_zero_of_degLt_zero cs hcs x, StarkField.mul_zero, StarkField.add_zero]

/-- After r arity-2 folding rounds from deg(f) < 2^r, the final polynomial
    evaluates to the same constant at every point (log_final_poly_len = 0). -/
theorem foldRounds_constant (βs : List F) (f : Poly F) (h : DegLt f (2 ^ βs.length)) (x y : F) :
    eval (foldRounds f βs) x = eval (foldRounds f βs) y := by
  have hd := foldRounds_degLt βs f h
  rw [eval_const_of_degLt_one _ hd x, eval_const_of_degLt_one _ hd y]

/-- Shipped FRI configuration checks: arity 2 (max_log_arity = 1) down to
    constant final polynomial (log_final_poly_len = 0), so folding rounds
    equal degree_bits on every bundle layer. -/
theorem shipped_fri_arity2_constant :
    MAX_LOG_ARITY = 1 ∧ LOG_FINAL_POLY_LEN = 0 ∧
    LEAF_FRI_ROUNDS = LEAF_DEGREE_BITS ∧
    BATCH_FRI_ROUNDS = BATCH_DEGREE_BITS ∧
    ROOT_FRI_ROUNDS = ROOT_DEGREE_BITS ∧
    SHRINK_FRI_ROUNDS = SHRINK_DEGREE_BITS := by
  decide

end Fri

#print axioms Fri.eval_even_odd
#print axioms Fri.eval_neg_even_odd
#print axioms Fri.fold_identity
#print axioms Fri.fold_identity_div
#print axioms Fri.fold_length
#print axioms Fri.fold_length_le
#print axioms Fri.fold_degLt
#print axioms Fri.foldRounds_length_le
#print axioms Fri.foldRounds_degLt
#print axioms Fri.eval_const_of_degLt_one
#print axioms Fri.foldRounds_constant
#print axioms Fri.shipped_fri_arity2_constant

end Ghost.StarkMath
