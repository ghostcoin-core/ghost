import TargetLimits

namespace Ghost.Clock

theorem onTime (p : Profile) (g h : Nat) : required p g h (g + interval p*h) = start p := by
  have lagZero : lag p g h (g + interval p*h) = 0 := by
    rw [lag,Int.natCast_add,Int.natCast_mul]
    omega
  rw [required,scheduled,lagZero]
  split
  · rfl
  · cases p <;> decide +kernel

theorem genesis (p : Profile) (g t : Nat) : required p g 0 t = start p := by
  simp [required]

theorem requiredBound (p : Profile) (g h t : Nat) :
    minimum ≤ required p g h t ∧ required p g h t ≤ maxValue := by
  rw [required]
  split
  · have := constants p
    omega
  · exact (exactQuotient p _).2

theorem timeOrder (p : Profile) {t u : Nat} (g h : Nat) (earlier : t ≤ u) :
    required p g h u ≤ required p g h t := by
  unfold required
  split
  · exact Nat.le_refl _
  · exact difficultyOrder p (exponentOrder (show lag p g h t ≤ lag p g h u by
      unfold lag
      omega))

theorem heightOrder (p : Profile) {h i : Nat} (g t : Nat) (child : 0 < h) (before : h ≤ i) :
    required p g h t ≤ required p g i t := by
  rw [required,if_neg (by omega : h ≠ 0),required,if_neg (by omega : i ≠ 0)]
  have le : lag p g i t ≤ lag p g h t := by
    cases p <;> simp only [lag,interval] <;> omega
  exact difficultyOrder p (exponentOrder le)

theorem earliestLatest {p : Profile} {g h prev t now : Nat}
    (valid : nodeTime prev t now = .accept) :
    required p g h (min (cutoff-1) (now+drift)) ≤ required p g h t ∧
    required p g h t ≤ required p g h (prev+1) := by
  have h1 := (exactTime _ _ _).mp valid
  unfold inRange at h1
  exact ⟨timeOrder p g h (by omega),timeOrder p g h (by omega)⟩

theorem atFloor (p : Profile) {g h t : Nat} (child : 0 < h)
    (late : 256 * (halfLife : Int) ≤ lag p g h t) : required p g h t = minimum := by
  have limit : 256 ≤ shifts (exponent (lag p g h t)) := by
    rw [wholeSeconds]
    unfold halfLife at *
    omega
  rw [required,if_neg (by omega : h ≠ 0),scheduled,(exactQuotient p _).1,upperClamp p limit]
  exact (constants p).2.2.2.2.2.2.2.1

theorem atMaximum (p : Profile) {g h t : Nat} (child : 0 < h)
    (early : lag p g h t < -256 * (halfLife : Int)) : required p g h t = maxValue := by
  let e := exponent (lag p g h t)
  have hi : shifts e - 16 ≤ -273 := by
    unfold e
    rw [wholeSeconds]
    unfold halfLife at *
    omega
  have zero := zeros (productRange p e).2 hi (by omega)
  have one : target p e = 1 := by
    rw [target,magnitude,zero,clip]
    decide
  rw [required,if_neg (by omega : h ≠ 0),scheduled,(exactQuotient p e).1,one,Nat.div_one]

end Ghost.Clock

#print axioms Ghost.Clock.onTime
#print axioms Ghost.Clock.genesis
#print axioms Ghost.Clock.requiredBound
#print axioms Ghost.Clock.timeOrder
#print axioms Ghost.Clock.heightOrder
#print axioms Ghost.Clock.earliestLatest
#print axioms Ghost.Clock.atFloor
#print axioms Ghost.Clock.atMaximum
