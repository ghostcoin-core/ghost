import Schedule

namespace Ghost.Clock

def polynomial (f : Nat) := c1*f + c2*(f*f) + c3*(f*f*f) + roundUp
def adjustment (f : Nat) := radix + polynomial f / 2^48

theorem cubicOrder {f g : Nat} (le : f ≤ g) : polynomial f ≤ polynomial g := by
  have square := Nat.mul_le_mul le le
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left c1 le) (Nat.mul_le_mul_left c2 square))
    (Nat.mul_le_mul_left c3 (Nat.mul_le_mul square le))) (Nat.le_refl _)

theorem factorOrder {f g : Nat} (le : f ≤ g) : adjustment f ≤ adjustment g :=
  Nat.add_le_add_left (Nat.div_le_div_right (cubicOrder le)) _

theorem rounded (f : Nat) :
    adjustment f = radix + ((c1*f + c2*f*f + c3*f*f*f + 2^47) >>> 48) := by
  simp only [adjustment,polynomial,roundUp,Nat.shiftRight_eq_div_pow,Nat.mul_assoc]

theorem maximumPolynomial :
    polynomial (radix-1) = 18446563080438344768 ∧ adjustment (radix-1) = 131071 ∧
    adjustment 0 = radix ∧ radix = 65536 := by decide

theorem fitsPolynomial {f : Nat} (bound : f < radix) : polynomial f < 2^64 := by
  exact Nat.lt_of_le_of_lt (cubicOrder (show f ≤ radix-1 by omega)) (by decide)

theorem fitsProducts {f : Nat} (bound : f < radix) :
    c1*f < 2^64 ∧ c2*f < 2^64 ∧ c2*f*f < 2^64 ∧
      c3*f < 2^64 ∧ c3*f*f < 2^64 ∧ c3*f*f*f < 2^64 := by
  have h := fitsPolynomial bound
  have near := maximumPolynomial.2.2.2
  have lt : f ≤ 65535 := by omega
  have single := Nat.mul_le_mul_left c2 lt
  have low := Nat.mul_le_mul_left c3 lt
  have mid := Nat.mul_le_mul low lt
  simp only [c2,c3] at single low mid
  simp only [polynomial,c2,c3,← Nat.mul_assoc] at h
  unfold c2 c3
  omega

theorem multiplierRange {f : Nat} (bound : f < radix) :
    radix ≤ adjustment f ∧ adjustment f < 2*radix := by
  have lower := factorOrder (Nat.zero_le f)
  have upper := factorOrder (show f ≤ radix-1 by omega)
  obtain ⟨_,h1,h2,h3⟩ := maximumPolynomial
  omega

theorem multiplierRounded (f : Nat) :
    (adjustment f - radix) * 2^48 ≤ polynomial f ∧
      polynomial f < (adjustment f - radix + 1) * 2^48 := by
  unfold adjustment
  omega

end Ghost.Clock

#print axioms Ghost.Clock.cubicOrder
#print axioms Ghost.Clock.factorOrder
#print axioms Ghost.Clock.rounded
#print axioms Ghost.Clock.maximumPolynomial
#print axioms Ghost.Clock.fitsPolynomial
#print axioms Ghost.Clock.fitsProducts
#print axioms Ghost.Clock.multiplierRange
#print axioms Ghost.Clock.multiplierRounded
