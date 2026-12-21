import ProfileRows

namespace Ghost.Variants

variable {p : Word} {t : Trace}

theorem policyByte (h : Projected policy p t) {i} (hi : i < 32) :
    hidden t policy.changeAt i < 256 := by
  have norm := normalize positions.2.2.1 policyAligned h
  have small := (amountBytes norm).2 i hi
  rw [sameOctet policy t 984 hi] at small
  exact small

theorem zeroPair (h : Projected policy p t) {j} (hj : j < 6) :
    hidden t policy.changeAt (30 - 2*j) = 0 ∧ hidden t policy.changeAt (31 - 2*j) = 0 := by
  have pairEq := h.rest.tie j hj
  have high := policyByte h (show 30-2*j < 32 by omega)
  have low := policyByte h (show 31-2*j < 32 by omega)
  rw [sameLimb h (by decide) (by omega) (by omega), h.zero rfl j hj] at pairEq
  unfold pair modulus at pairEq
  rw [Nat.mod_eq_of_lt (by omega)] at pairEq
  omega

theorem policyEmpty (h : Projected policy p t) : amount (hidden t policy.changeAt) = 0 := by
  suffices empty : ∀ i < 32, hidden t policy.changeAt i = (fun _ : Nat => 0) i by
    rw [sameAmount empty]
    decide
  intro i hi
  by_cases upper : i < 20
  · have small := policyByte h hi
    have zero := h.rest.high i upper
    unfold modulus at zero
    change hidden t policy.changeAt i = 0
    omega
  · let j := (31-i)/2
    have hj : j < 6 := by unfold j; omega
    have cases : i = 30-2*j ∨ i = 31-2*j := by unfold j; omega
    obtain ⟨left,right⟩ := zeroPair h hj
    change hidden t policy.changeAt i = 0
    rcases cases with eq | eq <;> rw [eq] <;> assumption

end Ghost.Variants

#print axioms Ghost.Variants.policyByte
#print axioms Ghost.Variants.zeroPair
#print axioms Ghost.Variants.policyEmpty
