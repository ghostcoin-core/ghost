import DifficultyOrder

namespace Ghost.Clock

def firstMinimum : Profile → Int
  | .fast => 25200
  | .slow => 28800

def lastMaximum : Profile → Int
  | .fast => -831600
  | .slow => -828000

def atLag (p : Profile) (d : Int) := difficulty p (exponent d)

theorem floorBoundary (p : Profile) :
    atLag p (firstMinimum p - 1) = 131098 ∧
    atLag p (firstMinimum p) = minimum := by cases p <;> decide +kernel

theorem ceilingBoundary (p : Profile) :
    atLag p (lastMaximum p) = maxValue ∧
    atLag p (lastMaximum p + 1) = maxValue / 2 := by cases p <;> decide +kernel

theorem floorExact (p : Profile) (d : Int) :
    atLag p d = minimum ↔ firstMinimum p ≤ d := by
  obtain ⟨before,atLimit⟩ := floorBoundary p
  have range := (exactQuotient p (exponent d)).2
  unfold atLag at *
  constructor
  · intro eq
    apply Classical.byContradiction
    intro lt
    have h := difficultyOrder p (exponentOrder (show d ≤ firstMinimum p - 1 by omega))
    unfold minimum at eq
    omega
  · intro le
    have h := difficultyOrder p (exponentOrder le)
    omega

theorem ceilingExact (p : Profile) (d : Int) :
    atLag p d = maxValue ↔ d ≤ lastMaximum p := by
  obtain ⟨atLimit,after⟩ := ceilingBoundary p
  have range := (exactQuotient p (exponent d)).2
  unfold atLag at *
  constructor
  · intro eq
    apply Classical.byContradiction
    intro lt
    have h := difficultyOrder p (exponentOrder (show lastMaximum p + 1 ≤ d by omega))
    have positive : 0 < maxValue := by decide
    omega
  · intro le
    have h := difficultyOrder p (exponentOrder le)
    omega

theorem exactLimits (p : Profile) {g h t : Nat} (child : 0 < h) :
    (required p g h t = minimum ↔ firstMinimum p ≤ lag p g h t) ∧
    (required p g h t = maxValue ↔ lag p g h t ≤ lastMaximum p) := by
  rw [required,if_neg (by omega : h ≠ 0)]
  exact ⟨floorExact p _,ceilingExact p _⟩

end Ghost.Clock

#print axioms Ghost.Clock.floorBoundary
#print axioms Ghost.Clock.ceilingBoundary
#print axioms Ghost.Clock.floorExact
#print axioms Ghost.Clock.ceilingExact
#print axioms Ghost.Clock.exactLimits
