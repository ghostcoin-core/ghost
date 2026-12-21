import Schedule

namespace Ghost.Bundle

theorem gasCapacity (room n : Nat) :
    n ≤ capacity room ↔ n ≤ wireLimit ∧ reserve n ≤ room := by
  unfold reserve capacity extraGas bodyBytes firstGas wireLimit
  split <;> split <;> omega

theorem tight (room : Nat) :
    capacity room ≤ wireLimit ∧ reserve (capacity room) ≤ room ∧
    (capacity room = wireLimit ∨ room < reserve (capacity room + 1)) := by
  have h := (gasCapacity room (capacity room)).mp (Nat.le_refl _)
  have k := mt (gasCapacity room (capacity room + 1)).mpr (by omega)
  omega

theorem strictCost {a b : Nat} (lt : a < b) : reserve a < reserve b := by
  unfold reserve extraGas bodyBytes firstGas
  split <;> split <;> omega

theorem noReserveWrap {n : Nat} (legal : n ≤ wireLimit) :
    (n - 1) * extraGas < 2^64 ∧ reserve n < 2^64 := by
  unfold wireLimit at legal
  unfold reserve extraGas firstGas bodyBytes
  split <;> omega

theorem noCapacityWrap {room : Nat} (bounded : room < 2^64) :
    1 + (room - firstGas) / extraGas < 2^64 ∧ capacity room < 2^31 := by
  unfold capacity extraGas bodyBytes firstGas wireLimit
  split <;> omega

theorem blockBoundary :
    capacity blockLimit = 31 ∧ reserve 31 = 29896072 ∧ reserve 32 = 30005448 := by
  decide

theorem blockMaximum {room n : Nat} (ceiling : room ≤ blockLimit)
    (fits : reserve n ≤ room) : n ≤ 31 := by
  unfold reserve extraGas firstGas bodyBytes at fits
  unfold blockLimit at ceiling
  split at fits <;> omega

theorem fullWireExceedsBlock : reserve wireLimit > blockLimit := by decide

/-- For local selection, under the maximum block size, any two individually
covered current-generation successes suffice. This is not a minimum count. -/
theorem twoPayments {a b n beta : Nat} (fits : reserve n ≤ blockLimit)
    (left : firstGas * beta ≤ a) (right : firstGas * beta ≤ b) :
    reserve n * beta ≤ a + b := by
  have small : reserve n ≤ firstGas + firstGas := Nat.le_trans fits (by decide)
  have h := Nat.mul_le_mul_right beta small
  rw [Nat.add_mul] at h
  omega

/-- One success at a positive exact base rate cannot pay for skipped bodies. -/
theorem singlePaymentShort {beta n : Nat} (positive : 0 < beta) (more : 1 < n) :
    firstGas * beta < reserve n * beta := by
  have lt : firstGas < reserve n := strictCost more
  exact Nat.mul_lt_mul_of_pos_right lt positive

end Ghost.Bundle

#print axioms Ghost.Bundle.gasCapacity
#print axioms Ghost.Bundle.tight
#print axioms Ghost.Bundle.strictCost
#print axioms Ghost.Bundle.noReserveWrap
#print axioms Ghost.Bundle.noCapacityWrap
#print axioms Ghost.Bundle.blockBoundary
#print axioms Ghost.Bundle.blockMaximum
#print axioms Ghost.Bundle.fullWireExceedsBlock
#print axioms Ghost.Bundle.twoPayments
#print axioms Ghost.Bundle.singlePaymentShort
