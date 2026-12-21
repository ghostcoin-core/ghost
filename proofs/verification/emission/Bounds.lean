import Rewards

namespace Ghost.Emission

variable {x v k n : Nat}

theorem bounded (x k n : Nat) : horner x k n ≤ one := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => exact Nat.sub_le _ _

theorem oneProduct {a b : Nat} (lower : a < one) (upper : b ≤ one) :
    a * b < 2^256 := by
  rw [← constants.2.2.2.2]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ upper)
    (Nat.mul_lt_mul_of_pos_right lower constants.1)

theorem fixedProduct {p : Profile} {r : Nat} (part : r < period p) :
    r * factor < 2^256 := by
  have h := (profiles p).2.1
  have big : 2102400 ≤ one := by decide
  exact oneProduct (Nat.lt_of_lt_of_le part (Nat.le_trans h big))
    (Nat.le_of_lt constants.2.1)

theorem resultProduct (p : Profile) (r : Nat) :
    initial p * frac p r < 2^256 :=
  oneProduct (Nat.lt_trans (profiles p).2.2.2.2.2 constants.2.2.2.1) (bounded ..)

theorem topScale (x : Nat) : x * one / one = x := Nat.mul_div_cancel x constants.1

theorem fractionBound (h : v ≤ one) (x : Nat) : x * v / one ≤ x :=
  Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left x h))
    (Nat.le_of_eq (topScale x))

theorem safeSubtraction (small : x < one) (k n : Nat) :
    dropAt x k (horner x (k+1) n) < one :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self ..) (fractionBound (bounded ..) x)) small

theorem safeRound (small : x < factor) (k n : Nat) :
    x * horner x (k+1) n < 2^256 ∧
    horner x k (n+1) + dropAt x k (horner x (k+1) n) = one ∧
    0 < horner x k (n+1) := by
  have low := Nat.lt_trans small constants.2.1
  have h := safeSubtraction low k n
  refine ⟨oneProduct low (bounded ..), ?_, ?_⟩ <;> rw [horner] <;> omega

/-- This lower bound keeps the change in the factor larger than the
rounding error it multiplies. It is used for the inner terms only. -/
theorem innerLower (h : x < factor) (inner : 2 ≤ k) (n : Nat) :
    5 * one ≤ 8 * horner x k n := by
  cases n with
  | zero => rw [horner]; omega
  | succ n =>
    have small := constants.2.2.1
    have d : dropAt x k (horner x (k+1) n) ≤ x / 2 :=
      Nat.le_trans (Nat.div_le_div_left inner (by decide))
        (Nat.div_le_div_right (fractionBound (bounded ..) x))
    rw [horner]
    omega

theorem zeroPhase (k n : Nat) : horner 0 k n = one := by
  cases n <;> simp [horner, dropAt]

end Ghost.Emission

#print axioms Ghost.Emission.bounded
#print axioms Ghost.Emission.oneProduct
#print axioms Ghost.Emission.fixedProduct
#print axioms Ghost.Emission.resultProduct
#print axioms Ghost.Emission.topScale
#print axioms Ghost.Emission.fractionBound
#print axioms Ghost.Emission.safeSubtraction
#print axioms Ghost.Emission.safeRound
#print axioms Ghost.Emission.innerLower
#print axioms Ghost.Emission.zeroPhase
