import Body
import Trees

namespace Ghost.Validation

def validateState (s : Post) := first (stateChecks s)

def postValid (s : Post) (roots : Prop) : Prop :=
  s.gas.1 = s.gas.2 ∧ s.bloom.1 = s.bloom.2 ∧ s.receipts.1 = s.receipts.2 ∧
  s.policy = false ∧ roots ∧ s.stateRoot.1 = s.stateRoot.2

theorem stateIff (s : Post) :
    validateState s = none ↔ postValid s (treeValid s.roots) := by
  simp only [validateState, firstClear, stateChecks, clearAppend, clearOne,
    issueIff, compareIff, treesIff, postValid, and_assoc]

theorem stateRejectedIff (s : Post) (e : Fault) :
    validateState s = some e ↔ earliest
      ([compareValues s.gas .gas, compareValues s.bloom .bloom,
        compareValues s.receipts .receipts, issue s.policy .policy] ++
        treeChecks rootFields s.roots ++ [compareValues s.stateRoot .stateRoot]) e :=
  firstRejected (stateChecks s) e

theorem treeRejectedIff (r : Roots) (e : Fault) :
    first (treeChecks rootFields r) = some e ↔
      ¬ absent r ∧ earliest (issue r.readError .treeRead ::
        rootFields.map (checkField r (hasLookups rootFields r))) e := by
  cases c : carries rootFields r <;> simp [treeChecks, c, ← absentIff, ← firstRejected, first]

theorem headerRejectedIff (london : Bool) (r : Roots) (e : Fault) :
    first (presenceChecks london r) = some e ↔
      earliest (presenceOrder.map (checkPresence london r)) e :=
  firstRejected _ _

-- ValidateState alone accepts omitted fields or just the base three. The
-- RandomX presence check removes both cases once EIP-1559 is active.
theorem randomXStateIff (london : Bool) (s : Post) :
    first (presenceChecks london s.roots ++ stateChecks s) = none ↔
      postValid s (if london then s.roots.readError = false ∧ complete s.roots
                   else absent s.roots) := by
  rw [firstClear, clearAppend, ← firstClear (stateChecks s), ← headerTreesIff]
  change clear _ ∧ validateState s = none ↔ _
  rw [stateIff]
  unfold postValid
  exact ⟨fun ⟨p,g,b,r,c,t,h⟩ => ⟨g,b,r,c,⟨p,t⟩,h⟩, fun ⟨g,b,r,c,⟨p,t⟩,h⟩ => ⟨p,g,b,r,c,t,h⟩⟩

-- This composes the two validator calls, with the intervening execution
-- supplied by the caller. No claim about execution or seal checking follows.
theorem validationIff (b : Body) (s : Post) :
    first (bodyChecks b ++ stateChecks s) = none ↔ bodyValid b ∧ postValid s (treeValid s.roots) := by
  rw [firstClear, clearAppend, ← firstClear, ← firstClear]
  exact and_congr (bodyIff b) (stateIff s)

theorem bodyStops (b : Body) (s : Post) (e : Fault) (rejected : validateBody b = some e) :
    first (bodyChecks b ++ stateChecks s) = some e := by
  obtain ⟨before, after, eq, ok⟩ := (firstRejected (bodyChecks b) e).mp rejected
  exact (firstRejected _ e).mpr ⟨before, after ++ stateChecks s, by simp [eq], ok⟩

#print axioms stateIff
#print axioms stateRejectedIff
#print axioms treeRejectedIff
#print axioms headerRejectedIff
#print axioms randomXStateIff
#print axioms validationIff
#print axioms bodyStops

end Ghost.Validation
