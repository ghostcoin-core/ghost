import WorkAddition

namespace Ghost.Clock

def width : Nat := 2^256

-- The high bit shifted out of the remainder participates in the
-- comparison. The subtraction itself has only the low word available.
def reduce (r bit d : Nat) : Nat × Nat :=
  let next := 2*r + bit
  let low := next % width
  if next ≥ width ∨ low ≥ d then (1,(low+width-d)%width)
  else (0,low)

theorem reduceOnce {r bit d : Nat} (rem : r < d) (fits : d < width) (low : bit ≤ 1) :
    let z := reduce r bit d
    z.2 + d*z.1 = 2*r + bit ∧ z.2 < d ∧ z.1 ≤ 1 := by
  simp only [reduce,width] at *
  split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

-- Consume the high bits first. The quotient here contains only the
-- already visited bits, with the next bit appended at the low end.
def divide : Nat → Nat → Nat → Nat × Nat
  | 0,_,_ => (0,0)
  | n+1,v,d =>
    let prev := divide n (v/2) d
    let next := reduce prev.2 (v%2) d
    (2*prev.1 + next.1,next.2)

theorem divisionStep {v d : Nat} {old next : Nat × Nat}
    (prior : old.2 + d*old.1 = v/2)
    (bit : next.2 + d*next.1 = 2*old.2 + v%2) :
    next.2 + d*(2*old.1 + next.1) = v := by
  rw [Nat.mul_add,Nat.mul_left_comm d 2]
  omega

theorem divided (n v d : Nat) (size : v < 2^n) (pos : 0 < d) (fits : d < width) :
    let q := divide n v d
    q.2 + d*q.1 = v ∧ q.2 < d ∧ q.1 < 2^n := by
  induction n generalizing v with
  | zero =>
    simp only [divide,Nat.pow_zero,Nat.mul_zero] at *
    omega
  | succ n ih =>
    rw [Nat.pow_succ] at size
    obtain ⟨prior,rem,small⟩ := ih (v/2) (by omega)
    obtain ⟨bit,reduced,binary⟩ := reduceOnce rem fits (show v%2 ≤ 1 by omega)
    simp only [divide,Nat.pow_succ]
    exact ⟨divisionStep prior bit,reduced,by omega⟩

theorem uintDivision {v d : Nat} (size : v ≤ maxValue) (pos : 0 < d) (fits : d ≤ maxValue) :
    divide 256 v d = (v/d,v%d) := by
  unfold maxValue at *
  have h := divided 256 v d (by omega) pos (by unfold width; omega)
  obtain ⟨q,r⟩ := (Nat.div_mod_unique pos).mpr ⟨h.1,h.2.1⟩
  exact Prod.ext q.symm r.symm

theorem anchorDivision (p : Profile) :
    (divide 256 maxValue (start p)).1 = anchor p ∧
      (divide 256 maxValue minimum).1 = ceiling := by
  obtain ⟨positive,small,large,_⟩ := constants p
  rw [uintDivision (Nat.le_refl maxValue) (by omega : 0 < start p) large,
    uintDivision (Nat.le_refl maxValue) positive (Nat.le_trans small large)]
  exact ⟨rfl,rfl⟩

theorem finalDivision (p : Profile) (e : Int) :
    (divide 256 maxValue (clientTarget p e)).1 = difficulty p e := by
  rw [exactClientTarget,(exactQuotient p e).1]
  obtain ⟨pos,le⟩ := targetRange p e
  have h := constants p
  have top : target p e ≤ maxValue := by unfold maxValue; omega
  rw [uintDivision (Nat.le_refl maxValue) pos top]

end Ghost.Clock

#print axioms Ghost.Clock.reduceOnce
#print axioms Ghost.Clock.divisionStep
#print axioms Ghost.Clock.divided
#print axioms Ghost.Clock.uintDivision
#print axioms Ghost.Clock.anchorDivision
#print axioms Ghost.Clock.finalDivision
