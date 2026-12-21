import Schedule

namespace Ghost.Bundle

theorem windowRange (h : Nat) :
    windowStart h ≤ h ∧ h - windowStart h ≤ 3 ∧ windowStart h % 4 = 0 := by
  unfold windowStart
  omega

theorem windowBounded {h : Nat} (inWord : h < 2^64) : windowStart h < 2^64 :=
  Nat.lt_of_le_of_lt (windowRange h).1 inWord

theorem lastWindow {h : Nat} (hasLast : windowStart h ≠ 0) :
    windowStart (windowStart h - 1) + 4 = windowStart h ∧
    h - windowStart (windowStart h - 1) ≤ 7 := by
  unfold windowStart at *
  omega

theorem genesisWindow (h : Nat) : windowStart h = 0 ↔ h < 4 := by
  unfold windowStart
  omega

theorem quoteGrows {u v : Nat} (lt : u < v) : price u < price v := by
  unfold price
  omega

theorem nominalExact (b : Nat) :
    b ≤ 10 * nominal b ∧ 10 * nominal b < b + 10 := by
  unfold nominal
  split <;> omega

theorem nominalCeiling (b n : Nat) : nominal b ≤ n ↔ b ≤ 10 * n := by
  have := nominalExact b
  omega

theorem nominalMonotone {b c : Nat} (le : b ≤ c) : nominal b ≤ nominal c :=
  (nominalCeiling _ _).mpr (Nat.le_trans le (nominalExact c).1)

theorem uniquePrice {u v gas : Nat} (pos : 0 < gas)
    (eq : charge u gas = charge v gas) : u = v := by
  have step : ∀ {a b : Nat}, a < b → charge a gas < charge b gas := by
    intro a b lt
    have h : basePart a gas < basePart b gas :=
      Nat.mul_lt_mul_of_pos_left (quoteGrows lt) pos
    have := nominalMonotone (Nat.le_of_lt h)
    unfold charge
    omega
  rcases Nat.lt_trichotomy u v with lt | same | gt
  · exact False.elim (Nat.ne_of_lt (step lt) eq)
  · exact same
  · exact False.elim (Nat.ne_of_lt (step gt) eq.symm)

end Ghost.Bundle

#print axioms Ghost.Bundle.windowRange
#print axioms Ghost.Bundle.windowBounded
#print axioms Ghost.Bundle.lastWindow
#print axioms Ghost.Bundle.genesisWindow
#print axioms Ghost.Bundle.quoteGrows
#print axioms Ghost.Bundle.nominalExact
#print axioms Ghost.Bundle.nominalCeiling
#print axioms Ghost.Bundle.nominalMonotone
#print axioms Ghost.Bundle.uniquePrice
