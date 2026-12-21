import LongDivision

namespace Ghost.Clock

def multiply : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,carry => carry
  | n+1,v,f,carry =>
    let t := (v%limb)*f + carry
    t%limb + limb * multiply n (v/limb) f (t/limb)

theorem withCarry (v : Nat) {f c : Nat} (fits : f < limb) (carry : c < f) :
    let t := (v%limb)*f + c
    t < 2^128 ∧ t/limb < f ∧ t%limb < limb := by
  have pos : 0 < limb := by decide
  have low := Nat.mod_lt v pos
  have limit : (v%limb)*f + c < f*limb := by
    apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left carry ((v%limb)*f))
    rw [← Nat.succ_mul,Nat.mul_comm f]
    exact Nat.mul_le_mul_right _ low
  exact ⟨Nat.lt_trans limit (Nat.mul_lt_mul_of_pos_right fits pos),
    (Nat.div_lt_iff_lt_mul pos).mpr limit,Nat.mod_lt _ pos⟩

theorem wideValue (n v f c : Nat) (word : v < limb^n) (fits : f < limb) (carry : c < f) :
    multiply n v f c = v*f+c := by
  induction n generalizing v c with
  | zero =>
    have h : v = 0 := by rw [Nat.pow_zero] at word; omega
    simp [multiply,h]
  | succ n ih =>
    have part : v/limb < limb^n := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < limb)]
      rw [Nat.pow_succ] at word
      exact word
    have bound := (withCarry v fits carry).2.1
    let t := (v%limb)*f+c
    simp only [multiply,ih _ _ part bound,Nat.mul_add,← Nat.add_assoc]
    have h := Nat.mod_add_div t limb
    have eq := congrArg (fun n => n*f) (Nat.mod_add_div v limb)
    simp only [Nat.add_mul,Nat.mul_assoc] at eq
    unfold t at h
    rw [← eq]
    unfold limb at *
    omega

theorem fullProduct (p : Profile) (e : Int) :
    multiply 4 (anchor p) (adjustment (fraction e)) 0 = product p e := by
  have h := constants p
  have factor := multiplierRange (splitExponent e).2
  have size : anchor p < limb^4 := by
    have width : limb^4 = 2^256 := by decide
    omega
  unfold radix at factor
  rw [wideValue _ _ _ _ size (by unfold limb; omega) (by omega),Nat.add_zero]
  rfl

end Ghost.Clock

#print axioms Ghost.Clock.withCarry
#print axioms Ghost.Clock.wideValue
#print axioms Ghost.Clock.fullProduct
