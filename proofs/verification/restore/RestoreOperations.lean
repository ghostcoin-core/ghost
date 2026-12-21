import WordPair

namespace Ghost.PIR

def subtractOnce (x : Nat) := if q ≤ x then x-q else x
def addMod (a b : Nat) := subtractOnce ((a+b)%base)
def subMod (a b : Nat) := if a ≥ b then a-b else (a+q)%base-b
def mulMod (a b : Nat) := (div64 (mul64 a b) q).2
def reduce128 (x : Pair) := (div64 ⟨x.high % q,x.low⟩ q).2

variable {a b x : Nat} {u : Pair}

theorem belowBase (small : x < 2*q) : x < base :=
  Nat.lt_trans small (by decide)

theorem once (small : x < 2*q) : subtractOnce x = x%q ∧ subtractOnce x < q := by
  have := qPositive
  unfold subtractOnce
  unfold q at *
  split <;> omega

theorem exactAddition (aa : a < q) (bb : b < q) :
    a+b < base ∧ addMod a b = (a+b)%q ∧ addMod a b < q := by
  have two : a+b < 2*q := by omega
  have small := belowBase two
  refine ⟨small,?_⟩
  unfold addMod
  rw [Nat.mod_eq_of_lt small]
  exact once two

theorem exactSubtraction (aa : a < q) (bb : b < q) :
    a+q < base ∧ subMod a b = (a+q-b)%q ∧ subMod a b < q := by
  have small : a+q < base := belowBase (by omega)
  refine ⟨small,?_⟩
  unfold subMod
  rw [Nat.mod_eq_of_lt small]
  unfold q at *
  split <;> omega

theorem lowerInput (aa : a < q) (bb : b < base) : a*b < q*base :=
  Nat.mul_lt_mul_of_lt_of_le aa (Nat.le_of_lt bb) positive

theorem validProduct (aa : a < q) (bb : b < base) : validDiv (mul64 a b) :=
  ⟨(fullProduct (Nat.lt_trans aa qFits) bb).1,
    (Nat.div_lt_iff_lt_mul positive).mpr (lowerInput aa bb)⟩

theorem exactMultiply (aa : a < q) (bb : b < q) :
    validDiv (mul64 a b) ∧ mulMod a b = (a*b)%q ∧ mulMod a b < q := by
  have ok := validProduct aa (Nat.lt_trans bb qFits)
  refine ⟨ok,?_,(division ok).2.1⟩
  change join (splitAtWord (a*b)) % q = _
  rw [joined]

theorem reductionInput (f : fits u) : validDiv ⟨u.high%q,u.low⟩ := by
  have rem := Nat.mod_lt u.high qPositive
  exact ⟨⟨Nat.lt_trans rem qFits,f.2⟩,rem⟩

theorem reduction (f : fits u) :
    reduce128 u = join u % q ∧ reduce128 u < q := by
  refine ⟨?_,(division (reductionInput f)).2.1⟩
  change (u.high % q * base + u.low) % q = (u.high * base + u.low) % q
  rw [Nat.add_mod, Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod]

end Ghost.PIR

#print axioms Ghost.PIR.belowBase
#print axioms Ghost.PIR.once
#print axioms Ghost.PIR.exactAddition
#print axioms Ghost.PIR.exactSubtraction
#print axioms Ghost.PIR.lowerInput
#print axioms Ghost.PIR.validProduct
#print axioms Ghost.PIR.exactMultiply
#print axioms Ghost.PIR.reductionInput
#print axioms Ghost.PIR.reduction
