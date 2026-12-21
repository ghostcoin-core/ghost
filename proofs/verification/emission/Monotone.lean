import Rounding

namespace Ghost.Emission

variable {x y : Nat}

/-- A simultaneous induction. A one-sided order alone would not justify
multiplying the next smaller term by the larger input. -/
theorem innerChange (dist : x + 4 ≤ y) (small : y < factor)
    (n k : Nat) (inner : 2 ≤ k) :
    horner y k n ≤ horner x k n ∧
    horner x k n ≤ horner y k n + (y-x)/2 + 1 := by
  induction n generalizing k with
  | zero => simp [horner]; omega
  | succ n ih =>
    have next : 2 ≤ k+1 := by omega
    obtain ⟨order, close⟩ := ih (k+1) next
    have products := productOrder dist small (innerLower small next n) close
    have base := fixedChange (x := x) (y := y) order (bounded ..)
    have inc := integerChange inner base
    have mono := Nat.div_le_div_right (c := k) (Nat.div_le_div_right (c := one) products)
    simp only [horner]
    unfold dropAt
    omega

theorem outerChange (dist : x + 4 ≤ y) (small : y < factor) (n : Nat) :
    horner y 1 (n+1) ≤ horner x 1 (n+1) := by
  have close := (innerChange dist small n 2 (by decide)).2
  have products := productOrder dist small (innerLower small (Nat.le_refl 2) n) close
  rw [horner, horner]
  exact Nat.sub_le_sub_left (Nat.div_le_div_right (Nat.div_le_div_right products)) _

theorem withinPeriod {p : Profile} {a b : Nat} (le : a ≤ b) (part : b < period p) :
    frac p b ≤ frac p a := by
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · exact eq ▸ Nat.le_refl _
  · exact outerChange (separated lt) (usable part) 23

theorem firstFraction (p : Profile) : frac p 0 = one := by
  simp [frac, scaled, zeroPhase]

theorem lastFraction (p : Profile) : one ≤ frac p (period p - 1) * 2 := by
  cases p <;> decide

theorem neverBelowHalf {p : Profile} {r : Nat} (part : r < period p) :
    one ≤ frac p r * 2 := by
  have endLt : period p - 1 < period p := by have := (profiles p).1; omega
  exact Nat.le_trans (lastFraction p) (Nat.mul_le_mul_right 2 (withinPeriod (by omega) endLt))

end Ghost.Emission

#print axioms Ghost.Emission.innerChange
#print axioms Ghost.Emission.outerChange
#print axioms Ghost.Emission.withinPeriod
#print axioms Ghost.Emission.firstFraction
#print axioms Ghost.Emission.lastFraction
#print axioms Ghost.Emission.neverBelowHalf
