import Timestamp
import FixedPoint

namespace Ghost.Clock

def lag (p : Profile) (g h t : Nat) : Int :=
  (t : Int) - g - (interval p : Int)*h

def exponent (d : Int) := d * radix / (halfLife : Int)
def shifts (e : Int) := e / (radix : Int)
def fraction (e : Int) := (e % (radix : Int)).toNat

theorem lagWidth {g h t : Nat} (p : Profile) (gen : g ≤ wordMax)
    (block : h ≤ wordMax) (time : t ≤ wordMax) :
    (interval p : Int)*h < 2^70 ∧ -(2^71) < lag p g h t ∧ lag p g h t < 2^64 ∧
      -(2^87) < lag p g h t * radix ∧ lag p g h t * radix < 2^80 := by
  unfold wordMax at *
  cases p <;> simp only [lag,interval,radix] <;> omega

theorem signedWidth {g h t : Nat} (p : Profile) (gen : g ≤ wordMax)
    (block : h ≤ wordMax) (time : t ≤ wordMax) :
    let d := lag p g h t
    let k := shifts (exponent d) - 16;
    -(2^127) ≤ d * radix ∧ d * radix < 2^127 ∧
    -(2^127) ≤ exponent d ∧ exponent d < 2^127 ∧ -(2^127) < k ∧ k < 2^127 := by
  have width := lagWidth p gen block time
  simp only [exponent,shifts,halfLife,radix] at *
  omega

theorem floorRule (d : Int) :
    exponent d * halfLife ≤ d * radix ∧ d * radix < (exponent d + 1) * halfLife := by
  simp only [exponent,radix,halfLife]
  omega

theorem splitExponent (e : Int) :
    shifts e * radix + (fraction e : Int) = e ∧ fraction e < radix := by
  simp only [shifts,fraction,radix]
  omega

theorem wholeSeconds (d : Int) : shifts (exponent d) = d / (halfLife : Int) := by
  simp only [exponent,shifts,radix,halfLife]
  omega

theorem rightSigned (e : Int) : e >>> 16 = shifts e := by
  rw [Int.shiftRight_eq_div_pow]
  rfl

theorem subFraction (e : Int) : e - ((shifts e) <<< 16) = (fraction e : Int) := by
  rw [Int.shiftLeft_eq]
  have h := (splitExponent e).1
  unfold radix at h
  omega

theorem maskedFraction (e : Int) :
    ((BitVec.ofInt 128 e) &&& (65535 : BitVec 128)).toNat = fraction e := by
  rw [BitVec.toNat_and,BitVec.toNat_ofInt]
  change (e % ↑(2^128 : Nat)).toNat &&& (2^16 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  unfold fraction radix
  omega

theorem exponentOrder {a b : Int} (h : a ≤ b) : exponent a ≤ exponent b := by
  apply Int.ediv_le_ediv (by decide : 0 < (halfLife : Int))
  exact Int.mul_le_mul_of_nonneg_right h (by decide)

theorem positionOrder {a b : Int} (h : a ≤ b) :
    shifts a < shifts b ∨ (shifts a = shifts b ∧ fraction a ≤ fraction b) := by
  have h₁ := splitExponent a
  have h₂ := splitExponent b
  unfold radix at h₁ h₂
  omega

end Ghost.Clock

#print axioms Ghost.Clock.lagWidth
#print axioms Ghost.Clock.signedWidth
#print axioms Ghost.Clock.floorRule
#print axioms Ghost.Clock.splitExponent
#print axioms Ghost.Clock.wholeSeconds
#print axioms Ghost.Clock.rightSigned
#print axioms Ghost.Clock.subFraction
#print axioms Ghost.Clock.maskedFraction
#print axioms Ghost.Clock.exponentOrder
#print axioms Ghost.Clock.positionOrder
