import Monotone

namespace Ghost.Emission

variable {p : Profile} {q r s : Nat}

theorem shiftFits (q : Nat) : 128 + min q shiftMax < 2^64 := by
  unfold shiftMax
  omega

theorem allShifts (n shift : Nat) (word : n < 2^256) (large : 256 ≤ shift) :
    n / 2^shift = 0 :=
  Nat.div_eq_of_lt (Nat.lt_of_lt_of_le word (Nat.pow_le_pow_right (by decide) large))

theorem decayFormula (p : Profile) (q r : Nat) :
    decayed p q r = (initial p * frac p r / one) / 2^(min q shiftMax) := by
  rw [decayed, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  rfl

theorem decayBound (p : Profile) (q r : Nat) :
    decayed p q r ≤ initial p / 2^(min q shiftMax) := by
  rw [decayFormula]
  exact Nat.div_le_div_right (fractionBound (bounded ..) _)

theorem atTail (p : Profile) (r : Nat) (late : 6 ≤ q) :
    decayed p q r ≤ floorReward p := by
  have floor : initial p / 2^6 ≤ floorReward p := by cases p <;> decide
  have enough : 6 ≤ min q shiftMax := by unfold shiftMax; omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) enough
  exact Nat.le_trans (decayBound p q r)
    (Nat.le_trans (Nat.div_le_div_left h (by decide)) floor)

theorem beforeCap (early : q < 6) : min (q+1) shiftMax = q+1 := by
  unfold shiftMax
  omega

theorem acrossPeriods (part : r < period p) (early : q < 6) (s : Nat) :
    decayed p (q+1) s ≤ decayed p q r := by
  have h := decayBound p (q+1) s
  rw [beforeCap early, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul] at h
  rw [decayFormula p q r, Nat.min_eq_left (by unfold shiftMax; omega : q ≤ shiftMax)]
  refine Nat.le_trans h (Nat.div_le_div_right ?_)
  have half := Nat.mul_le_mul_left (initial p) (neverBelowHalf part)
  rw [← Nat.mul_assoc] at half
  have i := Nat.mul_div_le (initial p) 2
  rw [Nat.mul_comm] at i
  have bound := Nat.mul_le_mul_right one i
  rw [Nat.mul_right_comm] at bound
  exact (Nat.le_div_iff_mul_le constants.1).mpr
    (Nat.le_of_mul_le_mul_right (Nat.le_trans bound half) (by decide))

end Ghost.Emission

#print axioms Ghost.Emission.shiftFits
#print axioms Ghost.Emission.allShifts
#print axioms Ghost.Emission.decayFormula
#print axioms Ghost.Emission.decayBound
#print axioms Ghost.Emission.atTail
#print axioms Ghost.Emission.beforeCap
#print axioms Ghost.Emission.acrossPeriods
