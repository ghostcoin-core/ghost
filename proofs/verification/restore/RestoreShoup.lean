import RestoreOperations

namespace Ghost.PIR

def shoup (w : Nat) := (div64 ⟨w,0⟩ q).1
def estimate (a w : Nat) := (mul64 a (shoup w)).high
def sub64 (x y : Nat) := (x % base + base - y % base) % base
def mulShoup (a w wp : Nat) :=
  subtractOnce (sub64 (a*w) ((mul64 a wp).high*q))

variable {a w x y : Nat}

theorem factorDefinition (w : Nat) : shoup w = w*base/q := by
  simp only [shoup,div64,join,Nat.add_zero]

theorem factorSafe (small : w < q) : validDiv ⟨w,0⟩ ∧ shoup w < base := by
  have valid : validDiv ⟨w,0⟩ := ⟨⟨Nat.lt_trans small qFits,positive⟩,small⟩
  exact ⟨valid,(division valid).1⟩

theorem errorIdentity (a w : Nat) :
    a*w*base = estimate a w*q*base + (a*shoup w%base)*q + a*(w*base%q) := by
  have expand : w*base = shoup w*q + w*base%q := by
    rw [factorDefinition,Nat.div_add_mod']
  have other : a*shoup w = estimate a w*base + a*shoup w%base := by
    simp only [estimate,mul64,splitAtWord,Nat.div_add_mod']
  calc
    _ = a*(w*base) := Nat.mul_assoc _ _ _
    _ = a*(shoup w*q + w*base%q) := congrArg (a * ·) expand
    _ = a*shoup w*q + a*(w*base%q) := by rw [Nat.mul_add, Nat.mul_assoc]
    _ = _ := by
      conv =>
        lhs
        rw [other,Nat.add_mul]
      ac_rfl

theorem estimateBelow (a w : Nat) : estimate a w*q ≤ a*w := by
  apply Nat.le_of_mul_le_mul_right _ positive
  rw [errorIdentity a w]
  omega

theorem estimateClose (small : a < base) (w : Nat) :
    a*w < estimate a w*q + 2*q := by
  have left : a*shoup w%base*q < base*q :=
    Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ positive) qPositive
  have right : a*(w*base%q) < base*q :=
    Nat.mul_lt_mul_of_lt_of_le small (Nat.le_of_lt (Nat.mod_lt _ qPositive)) qPositive
  apply Nat.lt_of_mul_lt_mul_right
  rw [errorIdentity a w,Nat.add_mul,Nat.mul_assoc 2,Nat.mul_comm q base]
  omega

theorem wrappedDifference (le : y ≤ x) (close : x-y < base) :
    sub64 x y = x-y := by
  have both := Nat.add_mod (x-y) y base
  rw [Nat.sub_add_cancel le,Nat.mod_eq_of_lt close] at both
  have fit := Nat.mod_lt y positive
  unfold sub64
  unfold base wordBits at *
  omega

theorem exactShoup (aa : a < base) (ww : w < q) :
    shoup w < base ∧ fits (mul64 a (shoup w)) ∧
    mulShoup a w (shoup w) = a*w%q ∧ mulShoup a w (shoup w) < q := by
  have small := (factorSafe ww).2
  refine ⟨small,(fullProduct aa small).1,?_⟩
  have le := estimateBelow a w
  have close := estimateClose aa w
  have rem : a*w - estimate a w*q < 2*q := by omega
  change subtractOnce (sub64 (a*w) (estimate a w*q)) = _ ∧
    subtractOnce (sub64 (a*w) (estimate a w*q)) < _
  rw [wrappedDifference le (belowBase rem)]
  have identity : (a*w - estimate a w*q)%q = a*w%q := by
    have h := Nat.add_mul_mod_self_right (a*w-estimate a w*q) (estimate a w) q
    rw [Nat.sub_add_cancel le] at h
    exact h.symm
  exact ⟨(once rem).1.trans identity,(once rem).2⟩

end Ghost.PIR

#print axioms Ghost.PIR.factorDefinition
#print axioms Ghost.PIR.factorSafe
#print axioms Ghost.PIR.errorIdentity
#print axioms Ghost.PIR.estimateBelow
#print axioms Ghost.PIR.estimateClose
#print axioms Ghost.PIR.wrappedDifference
#print axioms Ghost.PIR.exactShoup
