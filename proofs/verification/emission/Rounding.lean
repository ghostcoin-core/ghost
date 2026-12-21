import Bounds

namespace Ghost.Emission

variable {x y a b u v d k : Nat}

/-- Compare the two products before either integer division. The input
spacing is at least four ticks. This absorbs the entire rounding error. -/
theorem productOrder (dist : x + 4 ≤ y) (small : y < factor)
    (enough : 5 * one ≤ 8 * b) (close : a ≤ b + (y-x)/2 + 1) : x * a ≤ y * b := by
  have left : 4 * x ≤ 3 * one := by have := constants.2.2.1; omega
  have right : 4 * (a-b) ≤ 3 * (y-x) := by omega
  have lhs := Nat.mul_le_mul left right
  rw [Nat.mul_mul_mul_comm 4, Nat.mul_mul_mul_comm 3] at lhs
  have rhs := Nat.mul_le_mul_right (y-x) enough
  rw [Nat.mul_assoc, Nat.mul_assoc] at rhs
  have mul : x * (a-b) ≤ b * (y-x) := by omega
  rw [Nat.mul_sub, Nat.mul_comm b, Nat.sub_mul] at mul
  have lo := Nat.mul_le_mul_right b (by omega : x ≤ y)
  omega

theorem fixedChange (ab : b ≤ a) (bound : b ≤ one) :
    y * b / one ≤ x * a / one + (y-x) := by
  have h := Nat.mul_le_mul_left (y-x) bound
  rw [Nat.sub_mul] at h
  have := Nat.mul_le_mul_left x ab
  have le : y * b ≤ x * a + (y-x) * one := by omega
  have res := Nat.div_le_div_right (c := one) le
  rwa [Nat.add_mul_div_right _ _ constants.1] at res

theorem integerChange (inner : 2 ≤ k) (upper : v ≤ u + d) :
    v / k ≤ u / k + d / 2 + 1 := by
  have pos : 0 < k := by omega
  have tail := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (u / k))
  rw [Nat.succ_eq_add_one] at tail
  have room := Nat.mul_le_mul_left (d / 2 + 1) inner
  have bound : v < (u/k + 1 + (d/2 + 1)) * k := by
    rw [Nat.add_mul]
    omega
  have := (Nat.div_lt_iff_lt_mul pos).mpr bound
  omega

end Ghost.Emission

#print axioms Ghost.Emission.productOrder
#print axioms Ghost.Emission.fixedChange
#print axioms Ghost.Emission.integerChange
