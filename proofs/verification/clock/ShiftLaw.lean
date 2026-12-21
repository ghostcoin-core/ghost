import Schedule

namespace Ghost.Clock

def scale (x : Nat) (k : Int) :=
  if 0 ≤ k then x * 2 ^ k.toNat else x / 2 ^ (-k).toNat

theorem shifted (x : Nat) (k : Int) : scale x k =
    if 0 ≤ k then x <<< k.toNat else x >>> (-k).toNat := by
  simp only [scale,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]

theorem atZero (x : Nat) : scale x 0 = x := by simp [scale]

theorem amountOrder {x y : Nat} (h : x ≤ y) (k : Int) : scale x k ≤ scale y k := by
  unfold scale
  split
  · exact Nat.mul_le_mul_right _ h
  · exact Nat.div_le_div_right h

theorem changeShift (x : Nat) {s t : Int} (h : s ≤ t) : scale x s ≤ scale x t := by
  unfold scale
  split
  · rw [if_pos (show 0 ≤ t by omega)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  split
  · exact Nat.le_trans (Nat.div_le_self _ _) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  · exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_pos (by decide))

theorem double (x : Nat) (s : Int) : scale (2*x) s = scale x (s+1) := by
  by_cases h : 0 ≤ s
  · rw [scale,if_pos h,scale,if_pos (by omega : 0 ≤ s+1),
      show (s+1).toNat = s.toNat+1 by omega,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc]
  by_cases h' : s = -1
  · subst s
    change 2*x / 2 = scale x 0
    rw [Nat.mul_div_cancel_left _ (by decide),atZero]
  rw [scale,if_neg h,scale,if_neg (by omega : ¬0 ≤ s + 1),
    show (-s).toNat = (-(s+1)).toNat + 1 by omega,Nat.pow_succ,Nat.mul_comm _ 2,
    Nat.mul_div_mul_left _ _ (by decide)]

theorem zeros {x d : Nat} (width : x < 2^d) {k : Int} (right : k ≤ -(d : Int))
    (neg : k < 0) : scale x k = 0 := by
  rw [scale,if_neg (by omega : ¬0 ≤ k)]
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le width (Nat.pow_le_pow_right (by decide) (by omega)))

set_option exponentiation.threshold 512 in
theorem fitsLane {x : Nat} (width : x < 2^273) {k : Int} (limit : k ≤ 239) :
    scale x k < 2^512 := by
  apply Nat.lt_of_le_of_lt (changeShift x limit)
  change x * 2^239 < 2^(273+239)
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right width (Nat.pow_pos (by decide))

end Ghost.Clock

#print axioms Ghost.Clock.shifted
#print axioms Ghost.Clock.atZero
#print axioms Ghost.Clock.amountOrder
#print axioms Ghost.Clock.changeShift
#print axioms Ghost.Clock.double
#print axioms Ghost.Clock.zeros
#print axioms Ghost.Clock.fitsLane
