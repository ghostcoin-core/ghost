import ValidationTypes

namespace Ghost.Validation

def clear (checks : List (Option Fault)) : Prop := ∀ x ∈ checks, x = none

def earliest (checks : List (Option Fault)) (fault : Fault) : Prop :=
  ∃ before after, checks = before ++ some fault :: after ∧ clear before

theorem firstClear (checks : List (Option Fault)) : first checks = none ↔ clear checks := by
  induction checks with
  | nil => simp [first, clear]
  | cons x xs ih => cases x <;> simp [first, clear, ih]

theorem firstRejected (checks : List (Option Fault)) (fault : Fault) :
    first checks = some fault ↔ earliest checks fault := by
  constructor
  · induction checks with
    | nil => simp [first]
    | cons x xs ih =>
      cases x with
      | none =>
        intro h
        obtain ⟨before, after, eq, clean⟩ := ih h
        exact ⟨none :: before, after, by simp [eq], by simpa [clear] using clean⟩
      | some e =>
        simp only [first, Option.some.injEq]
        rintro rfl
        exact ⟨[], xs, rfl, by simp [clear]⟩
  · rintro ⟨before, after, rfl, clean⟩
    induction before with
    | nil => rfl
    | cons x xs ih =>
      have hx := clean x (by simp)
      subst x
      exact ih (fun y h => clean y (by simp [h]))

theorem issueIff (bad : Bool) (e : Fault) : issue bad e = none ↔ bad = false := by
  cases bad <;> simp [issue]

theorem compareIff (v : Values) (e : Fault) :
    compareValues v e = none ↔ v.1 = v.2 := by
  simp [compareValues, issueIff]

theorem clearAppend (xs ys : List (Option Fault)) :
    clear (xs ++ ys) ↔ clear xs ∧ clear ys := by
  simp [clear, or_imp, forall_and]

theorem clearOne (e : Option Fault) : clear [e] ↔ e = none := by
  simp [clear]

theorem issueRejected (bad : Bool) (x e : Fault) :
    issue bad x = some e ↔ bad = true ∧ e = x := by
  cases bad <;> simp [issue, eq_comm]

theorem comparisonRejected (v : Values) (x e : Fault) :
    compareValues v x = some e ↔ v.1 ≠ v.2 ∧ e = x := by
  simp [compareValues, issueRejected]

#print axioms firstClear
#print axioms firstRejected
#print axioms issueIff
#print axioms compareIff
#print axioms clearAppend
#print axioms clearOne
#print axioms issueRejected
#print axioms comparisonRejected

end Ghost.Validation
