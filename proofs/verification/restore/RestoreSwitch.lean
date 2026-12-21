import RestoreCarry

namespace Ghost.PIR

def shift (x : Nat) : Pair :=
  ⟨x >>> (wordBits-responseBits),(x <<< responseBits) % base⟩

def roundedInput (x : Nat) : Pair :=
  let low := add64 (shift x).low (q >>> 1)
  ⟨((shift x).high + low.high) % base,low.low⟩

def quotient (x : Nat) := (div64 (roundedInput x) q).1
def switchModulus (x : Nat) := (quotient x &&& mask) % 2^32
def round (x : Nat) := (x*response + q/2)/q

variable {x : Nat}

theorem halfQ : q >>> 1 = q/2 := by decide

theorem shiftWord (x : Nat) : shift x = splitAtWord (x*response) := by
  simp only [shift,splitAtWord,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  unfold response base wordBits responseBits
  congr 1
  omega

theorem numeratorBound (small : x < q) :
    x*response + q/2 < q*base ∧ x*response + q/2 < storage := by
  have lim : q*base < storage := by decide
  unfold response responseBits base wordBits q at *
  omega

theorem roundingCarry (small : x < q) :
    (shift x).high + (add64 (shift x).low (q >>> 1)).high < base ∧
    fits (roundedInput x) ∧ join (roundedInput x) = x*response + q/2 := by
  have scaled := fullProduct (Nat.lt_trans small qFits) (by decide : response < base)
  have lo : fits ⟨0,q >>> 1⟩ := by unfold fits; decide
  have eq : join ⟨0,q >>> 1⟩ = q/2 := by decide
  have enough : join (mul64 x response) + join ⟨0,q >>> 1⟩ < storage := by
    rw [scaled.2,eq]; exact (numeratorBound small).2
  have carry := (highFits scaled.1 lo enough).1
  have result := addPair scaled.1 lo enough
  rw [scaled.2,eq] at result
  have f := fullSum scaled.1.2 lo.2
  have ok : roundedInput x = increment (mul64 x response) ⟨0,q >>> 1⟩ := by
    simp only [roundedInput,increment,shiftWord,mul64,Nat.zero_add]
    have reduced : (add64 (mul64 x response).low (q >>> 1)).high < base := by
      exact Nat.lt_of_le_of_lt f.2.2 (by decide)
    simp only [mul64] at reduced
    rw [Nat.mod_eq_of_lt reduced]
  rw [ok,shiftWord]
  exact ⟨by simpa only [nextHigh,mul64,Nat.zero_add] using carry,result⟩

theorem safeRound (small : x < q) : validDiv (roundedInput x) := by
  have f := roundingCarry small
  have bound := (numeratorBound small).1
  refine ⟨f.2.1,?_⟩
  rw [← f.2.2] at bound
  unfold join at bound
  apply Nat.lt_of_not_ge
  intro ge
  have back := Nat.mul_le_mul_right base ge
  omega

theorem quotientExact (small : x < q) : quotient x = round x := by
  unfold quotient div64
  rw [(roundingCarry small).2.2]
  rfl

theorem nearest (x : Nat) :
    round x*q ≤ x*response + q/2 ∧ x*response ≤ round x*q + q/2 := by
  unfold round q
  omega

theorem roundBound (small : x < q) : round x ≤ response := by
  have := nearest x
  unfold q response responseBits at *
  omega

theorem roundedResult (small : x < q) :
    switchModulus x = round x % response ∧ switchModulus x < response := by
  have width := Nat.mod_lt (round x) (by decide : 0 < response)
  rw [switchModulus,quotientExact small,constants.2.2.2.2.2.1]
  have andEq : round x &&& (response-1) = round x%response :=
    Nat.and_two_pow_sub_one_eq_mod _ responseBits
  rw [andEq,Nat.mod_eq_of_lt (Nat.lt_trans width responseFits.1)]
  exact ⟨rfl,width⟩

theorem roundedAtEnd :
    round (q-1) = response ∧ switchModulus (q-1) = 0 := by decide

end Ghost.PIR

#print axioms Ghost.PIR.halfQ
#print axioms Ghost.PIR.shiftWord
#print axioms Ghost.PIR.numeratorBound
#print axioms Ghost.PIR.roundingCarry
#print axioms Ghost.PIR.safeRound
#print axioms Ghost.PIR.quotientExact
#print axioms Ghost.PIR.nearest
#print axioms Ghost.PIR.roundBound
#print axioms Ghost.PIR.roundedResult
#print axioms Ghost.PIR.roundedAtEnd
