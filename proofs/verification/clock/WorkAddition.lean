import HeaderWork

namespace Ghost.Clock

def limb := 2^64

def addLow (x y c : Nat) : Nat :=
  ((x+y)%limb + c)%limb

def addHigh (x y c : Nat) : Nat :=
  if x+y ≥ limb ∨ (x+y)%limb + c ≥ limb then 1 else 0

theorem lowCarry {x y c : Nat} (a : x < limb) (b : y < limb) (bit : c ≤ 1) :
    addLow x y c + limb * addHigh x y c = x+y+c ∧
    addLow x y c < limb ∧ addHigh x y c ≤ 1 := by
  simp only [addLow, addHigh, limb] at *
  split <;> omega

def addWords : Nat → Nat → Nat → Nat → Nat × Nat
  | 0,_,_,c => (0,c)
  | n+1,x,y,c =>
    let lo := addLow (x%limb) (y%limb) c
    let carry := addHigh (x%limb) (y%limb) c
    let rest := addWords n (x/limb) (y/limb) carry
    (lo + limb*rest.1, rest.2)

theorem addCorrect (n x y c : Nat) (a : x < limb^n) (b : y < limb^n) (bit : c ≤ 1) :
    let z := addWords n x y c
    z.1 + limb^n*z.2 = x+y+c ∧ z.1 < limb^n ∧ z.2 ≤ 1 := by
  induction n generalizing x y c with
  | zero =>
    simp only [Nat.pow_zero,addWords,Nat.one_mul] at *
    omega
  | succ n ih =>
    have pos : 0 < limb := by decide
    obtain ⟨split,low,carry⟩ := lowCarry (Nat.mod_lt x pos) (Nat.mod_lt y pos) bit
    rw [Nat.pow_succ] at a b
    obtain ⟨rest,small,last⟩ := ih (x/limb) (y/limb) _
      ((Nat.div_lt_iff_lt_mul pos).mpr a) ((Nat.div_lt_iff_lt_mul pos).mpr b) carry
    simp only [addWords,Nat.pow_succ]
    refine ⟨?_,?_,last⟩
    · rw [Nat.mul_comm (limb^n) limb,Nat.mul_assoc limb (limb^n),Nat.add_assoc,
        ← Nat.mul_add,rest]
      unfold limb at *
      omega
    · rw [Nat.mul_comm (limb^n) limb]
      unfold limb at *
      omega

def workAdd (x y : Nat) :=
  let pair := addWords 4 x y 0
  if pair.2 = 1 then none else some pair.1

theorem noWrap {x y : Nat} (hx : x ≤ maxValue) (hy : y ≤ maxValue) :
    workAdd x y = checkedSum x y := by
  have size : limb^4 = maxValue + 1 := by decide
  have full := addCorrect 4 x y 0 (by omega) (by omega) (by decide)
  simp only [size] at full
  simp only [workAdd,checkedSum]
  unfold maxValue at *
  split <;> split
  · exfalso; omega
  · rfl
  · congr 1; omega
  · exfalso; omega

end Ghost.Clock

#print axioms Ghost.Clock.lowCarry
#print axioms Ghost.Clock.addCorrect
#print axioms Ghost.Clock.noWrap
