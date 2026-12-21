import Order

namespace Ghost.Emission

theorem issuanceStep (p : Profile) (h : Nat) :
    issued p (h+1) = issued p h + reward p (h+1) := by
  rw [issued, reward, if_neg (Nat.succ_ne_zero h), Nat.add_sub_cancel]

theorem issuedBounds (p : Profile) (h : Nat) :
    h * floorReward p ≤ issued p h ∧ issued p h ≤ h * initial p := by
  induction h with
  | zero => simp [issued]
  | succ n ih =>
    have inc := interval p n
    rw [issued, Nat.succ_mul, Nat.succ_mul]
    exact ⟨Nat.add_le_add ih.1 inc.1, Nat.add_le_add ih.2 inc.2⟩

theorem issuanceWidth (p : Profile) {h : Nat} (width : h < 2^64) :
    issued p h < 2^128 := by
  have i := (profiles p).2.2.2.2.2
  have lt := Nat.mul_lt_mul_of_pos_right width (by decide : 0 < 2^64)
  have bound := Nat.mul_le_mul_left h (Nat.le_of_lt i)
  exact Nat.lt_of_le_of_lt (issuedBounds p h).2
    (Nat.lt_of_le_of_lt bound (by rw [show (2:Nat)^128 = 2^64 * 2^64 by decide]; exact lt))

theorem tailExact (p : Profile) {start : Nat} (late : 6 * period p ≤ start) (n : Nat) :
    issued p (start+n) = issued p start + n * floorReward p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, issued, ih, tailFromSix (by omega), Nat.succ_mul, Nat.add_assoc]

theorem fixedGrowth (p : Profile) (start n : Nat) :
    issued p start + n * floorReward p ≤ issued p (start+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ start n, issued.eq_2, Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.add_le_add ih (interval p _).1

theorem strictlyIssued (p : Profile) (h : Nat) : issued p h < issued p (h+1) := by
  have pos := (profiles p).2.2.2.1
  have inc := (interval p h).1
  rw [issued]
  omega

/-- Issuance in the tail is a fixed increase, even when the shift saturates.
No claim of a fixed maximum at an infinite horizon is made. -/
theorem permanentFloor (p : Profile) {h : Nat} (late : 6 * period p < h) :
    reward p h = floorReward p := by
  rw [reward, if_neg (by omega)]
  exact tailFromSix (by omega)

end Ghost.Emission

#print axioms Ghost.Emission.issuanceStep
#print axioms Ghost.Emission.issuedBounds
#print axioms Ghost.Emission.issuanceWidth
#print axioms Ghost.Emission.tailExact
#print axioms Ghost.Emission.fixedGrowth
#print axioms Ghost.Emission.strictlyIssued
#print axioms Ghost.Emission.permanentFloor
