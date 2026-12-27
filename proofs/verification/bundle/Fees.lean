import Window

namespace Ghost.Bundle

def modulus : Nat := 2^256

/-- The tests for conversion and overflow on the single growth step. Values
with a negative sign or missing reference are excluded before this model. -/
def quoted (u gas : Nat) : Prop :=
  u < modulus ∧ u + u / 8 < modulus ∧ u + u / 8 + u / 20000 < modulus ∧
  price u < modulus ∧ basePart u gas < modulus ∧ charge u gas < modulus

def covered (u gas beta : Nat) : Prop :=
  quoted u gas ∧ beta < modulus ∧ burn u gas beta < modulus ∧
  burn u gas beta ≤ charge u gas

theorem priceUp (u : Nat) : u < price u := by
  unfold price
  omega

theorem validQuote {u gas : Nat} (pos : 0 < gas) :
    quoted u gas ↔ charge u gas < modulus := by
  have h : price u ≤ basePart u gas := Nat.le_mul_of_pos_left _ pos
  have hp : u + u / 8 + u / 20000 < price u := Nat.lt_succ_self _
  unfold quoted charge
  omega

/-- In Go the ceiling increment uses AddUint64 without an overflow flag. -/
theorem ceilingSafe {base : Nat} (bound : base < modulus) :
    base / 10 + 1 < modulus ∧ nominal base < modulus := by
  have := nominalExact base
  have h : 10 < modulus := by decide
  omega

theorem burnCovers (u gas beta : Nat) : gas * beta ≤ burn u gas beta :=
  Nat.mul_le_mul_left _ (Nat.le_max_left ..)

theorem nominalCovered (u gas beta : Nat) : basePart u gas ≤ burn u gas beta :=
  Nat.mul_le_mul_left _ (Nat.le_max_right ..)

theorem coverIff {u gas beta : Nat} (pos : 0 < gas) :
    covered u gas beta ↔ charge u gas < modulus ∧ gas * beta ≤ charge u gas := by
  rw [covered, validQuote pos]
  have h := burnCovers u gas beta
  have hβ : beta ≤ gas * beta := Nat.le_mul_of_pos_left _ pos
  have hb : basePart u gas ≤ charge u gas := Nat.le_add_right ..
  have exactMax : burn u gas beta = gas * beta ∨ burn u gas beta = basePart u gas := by
    unfold burn basePart
    rcases Nat.le_total beta (price u) with lo | hi
    · exact .inr (by rw [Nat.max_eq_right lo])
    · exact .inl (by rw [Nat.max_eq_left hi])
  omega

theorem exactSplit {u gas beta : Nat} (ok : covered u gas beta) :
    burn u gas beta + tip u gas beta = charge u gas ∧
    gas * beta ≤ burn u gas beta ∧ tip u gas beta ≤ nominal (basePart u gas) ∧
    tip u gas beta < modulus ∧ charge u gas < modulus := by
  have bound := ok.1.2.2.2.2.2
  have h := ok.2.2.2
  have := burnCovers u gas beta
  have := nominalCovered u gas beta
  unfold tip
  unfold charge at *
  omega

theorem uncut {u gas beta : Nat} (low : beta ≤ price u) :
    burn u gas beta = basePart u gas ∧ tip u gas beta = nominal (basePart u gas) := by
  simp [tip, burn, charge, basePart, Nat.max_eq_right low]

theorem absorbed {u gas beta : Nat} (high : price u ≤ beta)
    (ok : covered u gas beta) :
    burn u gas beta = gas * beta ∧ tip u gas beta + gas * (beta - price u) =
      nominal (basePart u gas) := by
  have h := (exactSplit ok).1
  have eq : burn u gas beta = gas * beta := by simp [burn, Nat.max_eq_left high]
  have le : basePart u gas ≤ gas * beta := Nat.mul_le_mul_left _ high
  rw [Nat.mul_sub]
  unfold charge basePart at *
  omega

/-- Recover the base part from a paid reveal amount, without knowing the
    quote window or using the node's calculation of the tip. -/
theorem recoverBase (b : Nat) : 10 * (b + nominal b) / 11 = b := by
  have := nominalExact b
  omega

/-- The independent tally used in the Guard supply test. A valid quote
    determines the same burn even if the including block raised its price. -/
def receiptBurn (paid gas beta : Nat) : Nat :=
  max (gas * beta) (10 * paid / 11)

theorem recoverBurn (u gas beta : Nat) :
    receiptBurn (charge u gas) gas beta = burn u gas beta := by
  unfold receiptBurn charge
  rw [recoverBase]
  unfold basePart burn
  rcases Nat.le_total beta (price u) with lo | hi
  · rw [Nat.max_eq_right lo, Nat.max_eq_right (Nat.mul_le_mul_left gas lo)]
  · rw [Nat.max_eq_left hi, Nat.max_eq_left (Nat.mul_le_mul_left gas hi)]

theorem receiptPayment {u gas beta : Nat} (ok : covered u gas beta) :
    receiptBurn (charge u gas) gas beta + tip u gas beta = charge u gas := by
  rw [recoverBurn]
  exact (exactSplit ok).1

end Ghost.Bundle

#print axioms Ghost.Bundle.priceUp
#print axioms Ghost.Bundle.validQuote
#print axioms Ghost.Bundle.ceilingSafe
#print axioms Ghost.Bundle.burnCovers
#print axioms Ghost.Bundle.nominalCovered
#print axioms Ghost.Bundle.coverIff
#print axioms Ghost.Bundle.exactSplit
#print axioms Ghost.Bundle.uncut
#print axioms Ghost.Bundle.absorbed

#print axioms Ghost.Bundle.recoverBase
#print axioms Ghost.Bundle.recoverBurn
#print axioms Ghost.Bundle.receiptPayment
