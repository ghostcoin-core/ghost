import RestoreStage

namespace Ghost.PIR

-- Both directions use groups of two consecutive runs of length stride.
def halves (groups stride : Nat) := 0 < groups ∧ 0 < stride ∧ groups*(2*stride) = n
def startAt (i stride : Nat) := i*(2*stride)

variable {m s i j t u x : Nat}

theorem transformShape {level : Nat} (active : level < logN) :
    halves (2^level) (2^(logN-1-level)) := by
  refine ⟨Nat.two_pow_pos _,Nat.two_pow_pos _,?_⟩
  rw [← Nat.pow_succ',← Nat.pow_add]
  have size : level+(logN-1-level).succ = logN := by omega
  rw [size]
  exact constants.2.2.1.symm

theorem stageBounds (shape : halves m s) (group : i < m) (index : j < s) :
    0 < m+i ∧ m+i < n ∧ startAt i s + j < startAt i s + j + s ∧
    startAt i s + j + s < n := by
  have eq := shape.2.2
  have pos := shape.2.1
  have span := Nat.mul_le_mul_right (2*s) (show i+1 ≤ m from group)
  rw [Nat.succ_mul,eq] at span
  have room := Nat.mul_le_mul_left m (show 2 ≤ 2*s by omega)
  rw [eq] at room
  unfold startAt
  omega

theorem distinctGroups (group : i < t) (index : j < s) :
    startAt i s + j + s < startAt t s + u := by
  have lower := Nat.mul_le_mul_right (2*s) (show i+1 ≤ t from group)
  rw [Nat.succ_mul] at lower
  unfold startAt
  omega

def belongs (s i j x : Nat) :=
  x = startAt i s + j ∨ x = startAt i s + j + s

theorem everyCoordinate (shape : halves m s) (valid : x < n) :
    ∃ i < m, ∃ j < s, belongs s i j x := by
  have span := shape.2.1
  have size : 0 < 2*s := by omega
  have eq := shape.2.2
  have width := Nat.mod_lt x size
  have full := Nat.div_add_mod' x (2*s)
  refine ⟨x/(2*s),(Nat.div_lt_iff_lt_mul size).mpr (by omega),?_⟩
  by_cases lower : x%(2*s) < s
  · exact ⟨x%(2*s),lower,Or.inl full.symm⟩
  · refine ⟨x%(2*s)-s,by omega,Or.inr ?_⟩
    unfold startAt
    omega

theorem uniquePair (a : belongs s i j x) (b : belongs s t u x)
    (first : j < s) (second : u < s) : i = t ∧ j = u := by
  unfold belongs at a b
  rcases Nat.lt_trichotomy i t with lt|eq|gt
  · have := distinctGroups (u := u) lt first
    omega
  · subst t; omega
  · have := distinctGroups (u := j) gt second
    omega

end Ghost.PIR

#print axioms Ghost.PIR.transformShape
#print axioms Ghost.PIR.stageBounds
#print axioms Ghost.PIR.distinctGroups
#print axioms Ghost.PIR.everyCoordinate
#print axioms Ghost.PIR.uniquePair
