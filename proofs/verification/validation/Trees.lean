import First
import ValidationLayout

namespace Ghost.Validation

def lookup : Field → Bool
  | .coinTreeRoot | .dataTreeRoot | .dataMarkerRoot => false
  | _ => true

def absent (r : Roots) : Prop := ∀ f, r.remote f = none

def baseOnly (r : Roots) : Prop :=
  ∀ f, r.remote f = if lookup f then none else some (r.actual f)

def complete (r : Roots) : Prop := ∀ f, r.remote f = some (r.actual f)

def treeValid (r : Roots) : Prop :=
  absent r ∨ (r.readError = false ∧ (baseOnly r ∨ complete r))

theorem rootLayout : rootFields =
    [(.coinTreeRoot, false), (.dataTreeRoot, false), (.dataMarkerRoot, false),
     (.coinLookupRoot, true), (.dataLookupRoot, true), (.coinMarkerRoot, true),
     (.lookupDigest, true)] := rfl

theorem presenceLayout : presenceOrder = rootFields.map Prod.fst := rfl

theorem fieldMembership (f : Field) (l : Bool) :
    (f, l) ∈ rootFields ↔ l = lookup f := by
  cases f <;> cases l <;> decide

theorem allFields (P : Field × Bool → Prop) :
    (∀ x ∈ rootFields, P x) ↔ ∀ f, P (f, lookup f) := by
  constructor
  · exact fun h f => h _ ((fieldMembership f _).mpr rfl)
  · rintro h ⟨f,l⟩ mem
    obtain rfl := (fieldMembership f l).mp mem
    exact h f

theorem absentIff (r : Roots) : carries rootFields r = false ↔ absent r := by
  rw [carries, List.any_eq_false, allFields]
  simp [absent]

theorem noLookupsIff (r : Roots) :
    hasLookups rootFields r = false ↔ ∀ f, lookup f = true → r.remote f = none := by
  rw [hasLookups, List.any_eq_false, allFields]
  simp

theorem checkFieldIff (r : Roots) (active : Bool) (f : Field) :
    checkField r active (f, lookup f) = none ↔
      (lookup f = false ∨ active = true) → r.remote f = some (r.actual f) := by
  cases l : lookup f <;> cases active <;> cases h : r.remote f <;>
    simp [checkField, h, compareIff]

theorem fieldsIff (r : Roots) :
    clear (rootFields.map (checkField r (hasLookups rootFields r))) ↔ baseOnly r ∨ complete r := by
  rw [clear, List.forall_mem_map, allFields]
  simp only [checkFieldIff]
  constructor
  · intro h
    cases active : hasLookups rootFields r with
    | false =>
      left
      intro f
      cases l : lookup f with
      | true => exact (noLookupsIff r).mp active f l
      | false => exact h f (.inl l)
    | true => exact .inr (fun f => h f (.inr active))
  · rintro (base | full) f required
    · have off := (noLookupsIff r).mpr (fun g hg => by simpa [hg] using base g)
      simp [off] at required
      simpa [required] using base f
    · exact full f

theorem clearCons (e : Option Fault) (es : List (Option Fault)) :
    clear (e :: es) ↔ e = none ∧ clear es := by
  simp [clear]

theorem treesIff (r : Roots) : clear (treeChecks rootFields r) ↔ treeValid r := by
  cases c : carries rootFields r with
  | false => simp [treeChecks, c, clear, treeValid, (absentIff r).mp c]
  | true =>
    have someField : ¬ absent r := by simp [← absentIff, c]
    simp [treeChecks, c, clearCons, issueIff, fieldsIff, treeValid, someField]

def presenceChecks (london : Bool) (r : Roots) := presenceOrder.map (checkPresence london r)

theorem presenceIff (london : Bool) (r : Roots) :
    clear (presenceChecks london r) ↔ ∀ f, (r.remote f).isSome = london := by
  rw [clear, presenceChecks, presenceLayout, List.forall_mem_map, List.forall_mem_map, allFields]
  simp [checkPresence, issueIff]

theorem headerTreesIff (london : Bool) (r : Roots) :
    clear (presenceChecks london r) ∧ treeValid r ↔
      if london then r.readError = false ∧ complete r else absent r := by
  rw [presenceIff]
  cases london with
  | false =>
    simp [treeValid, absent]
    exact Or.inl
  | true =>
    constructor
    · rintro ⟨present, empty | ⟨ok, base | full⟩⟩
      · have h := present .coinTreeRoot
        simp [empty .coinTreeRoot] at h
      · have h := present .lookupDigest
        simp [base .lookupDigest, lookup] at h
      · exact ⟨ok, full⟩
    · rintro ⟨ok, full⟩
      exact ⟨fun f => by simp [full f], .inr ⟨ok, .inr full⟩⟩

theorem treeReadFirst (r : Roots) (carried : ¬ absent r) (failed : r.readError = true) :
    first (treeChecks rootFields r) = some .treeRead := by
  have h : carries rootFields r = true := by simpa [← absentIff] using carried
  simp [treeChecks, h, failed, issue, first]

theorem fieldRejected (r : Roots) (active : Bool) (f : Field) (e : Fault) :
    checkField r active (f, lookup f) = some e ↔
      (lookup f = false ∨ active = true) ∧
      ((r.remote f = none ∧ e = .missing f) ∨
       (r.remote f ≠ none ∧ r.remote f ≠ some (r.actual f) ∧ e = .mismatch f)) := by
  cases l : lookup f <;> cases active <;> cases h : r.remote f <;>
    simp [checkField, h, comparisonRejected, eq_comm (b := e)]

theorem presenceRejected (london : Bool) (r : Roots) (f : Field) (e : Fault) :
    checkPresence london r f = some e ↔
      (london = true ∧ r.remote f = none ∧ e = .missing f) ∨
      (london = false ∧ r.remote f ≠ none ∧ e = .unexpected) := by
  cases london <;> cases h : r.remote f <;> simp [checkPresence, h, issueRejected]

#print axioms rootLayout
#print axioms presenceLayout
#print axioms fieldMembership
#print axioms allFields
#print axioms absentIff
#print axioms noLookupsIff
#print axioms checkFieldIff
#print axioms fieldsIff
#print axioms clearCons
#print axioms treesIff
#print axioms presenceIff
#print axioms headerTreesIff
#print axioms treeReadFirst
#print axioms fieldRejected
#print axioms presenceRejected

end Ghost.Validation
