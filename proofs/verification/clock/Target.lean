import Elapsed
import ShiftLaw

namespace Ghost.Clock

def ceiling := maxValue / minimum
def anchor (p : Profile) := maxValue / start p
def product (p : Profile) (e : Int) := anchor p * adjustment (fraction e)
def magnitude (p : Profile) (e : Int) := scale (product p e) (shifts e - 16)
def clip (v : Nat) := min ceiling (max 1 v)
def target (p : Profile) (e : Int) := clip (magnitude p e)
def difficulty (p : Profile) (e : Int) := max minimum (maxValue / target p e)
def scheduled (p : Profile) (g h t : Nat) := difficulty p (exponent (lag p g h t))
def required (p : Profile) (g h t : Nat) := if h = 0 then start p else scheduled p g h t

theorem constants (p : Profile) : 1 ≤ minimum ∧ minimum ≤ start p ∧ start p ≤ maxValue ∧
    1 ≤ anchor p ∧ anchor p ≤ ceiling ∧ 1 ≤ ceiling ∧ ceiling < 2^256 ∧
    maxValue / ceiling = minimum ∧ maxValue / anchor p = start p := by
  cases p <;> decide +kernel

set_option exponentiation.threshold 512 in
theorem productRange (p : Profile) (e : Int) :
    radix ≤ product p e ∧ product p e < 2^273 := by
  obtain ⟨_,_,_,lo,hi,_,cap,_⟩ := constants p
  obtain ⟨lower,upper⟩ := multiplierRange (splitExponent e).2
  constructor
  · simpa only [Nat.one_mul] using Nat.mul_le_mul lo lower
  · have h := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_le_of_lt hi cap) upper
    rw [show 2*radix = 2^17 by decide] at h
    rw [show 273 = 256 + 17 by decide,Nat.pow_add]
    exact h

theorem withinShift (p : Profile) {a b : Int} (eq : shifts a = shifts b)
    (le : fraction a ≤ fraction b) : magnitude p a ≤ magnitude p b := by
  unfold magnitude
  rw [eq]
  exact amountOrder (Nat.mul_le_mul_left _ (factorOrder le)) _

theorem betweenShifts (p : Profile) {a b : Int} (lt : shifts a < shifts b) :
    magnitude p a ≤ magnitude p b := by
  have low := (multiplierRange (splitExponent b).2).1
  have high := (multiplierRange (splitExponent a).2).2
  have le : adjustment (fraction a) ≤ 2 * adjustment (fraction b) := by omega
  have bound : product p a ≤ 2 * product p b := by
    rw [product,product,Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_left _ le
  unfold magnitude
  apply Nat.le_trans (amountOrder bound _)
  rw [double]
  exact changeShift _ (by omega)

theorem targetMonotone (p : Profile) {a b : Int} (le : a ≤ b) :
    target p a ≤ target p b := by
  have h : magnitude p a ≤ magnitude p b := by
    rcases positionOrder le with lt | ⟨eq,bound⟩
    · exact betweenShifts p lt
    · exact withinShift p eq bound
  unfold target clip
  omega

theorem targetRange (p : Profile) (e : Int) : 1 ≤ target p e ∧ target p e ≤ ceiling := by
  have h := constants p
  unfold target clip
  omega

theorem exactQuotient (p : Profile) (e : Int) :
    difficulty p e = maxValue / target p e ∧
    minimum ≤ difficulty p e ∧ difficulty p e ≤ maxValue := by
  obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := constants p
  obtain ⟨pos,cap⟩ := targetRange p e
  have low := Nat.div_le_div_left (a := maxValue) cap pos
  have high := Nat.div_le_self maxValue (target p e)
  unfold difficulty
  omega

theorem difficultyOrder (p : Profile) {a b : Int} (le : a ≤ b) :
    difficulty p b ≤ difficulty p a := by
  rw [(exactQuotient p a).1,(exactQuotient p b).1]
  exact Nat.div_le_div_left (targetMonotone p le) (targetRange p a).1

end Ghost.Clock

#print axioms Ghost.Clock.constants
#print axioms Ghost.Clock.productRange
#print axioms Ghost.Clock.withinShift
#print axioms Ghost.Clock.betweenShifts
#print axioms Ghost.Clock.targetMonotone
#print axioms Ghost.Clock.targetRange
#print axioms Ghost.Clock.exactQuotient
#print axioms Ghost.Clock.difficultyOrder
