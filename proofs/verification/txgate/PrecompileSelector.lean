import Precompiles
import SelectorRows

namespace Ghost.TxGate

-- Updating only the queried entry agrees with constructing the entire
-- table, including when several registrations overwrite the same entry.
theorem registrationExact {α : Type} (base : Nat → Option α) (entries : List (Nat × α)) (q : Nat) :
    nodePointRegistration base entries q = nodeFullRegistration base entries q := by
  induction entries generalizing base with
  | nil => rfl
  | cons e es ih =>
    let next : Nat → Option α := fun k => if k = e.1 then some e.2 else base k
    have seed : (if e.1 = q then some e.2 else base q) = next q := by
      simp [next, eq_comm]
    simp only [nodePointRegistration, nodeFullRegistration, List.foldl_cons, seed]
    exact ih next

theorem registrationMember {α : Type} (base : Nat → Option α) (entries : List (Nat × α)) (q : Nat) :
    (nodeFullRegistration base entries q).isSome = true ↔
      (base q).isSome = true ∨ q ∈ entries.map Prod.fst := by
  induction entries generalizing base with
  | nil => simp [nodeFullRegistration]
  | cons e es ih =>
    let next : Nat → Option α := fun k => if k = e.1 then some e.2 else base k
    change (nodeFullRegistration next es q).isSome = true ↔ _
    rw [ih]
    by_cases hit : q = e.1 <;> simp [next, hit]

def selectorBase (a : Nat) : Option SelectedContract :=
  if a ∈ nodeBaseAddresses then some (.base a) else none

-- Each invocation has its own answers. Entry 2565 is only read when
-- entry 198 is enabled. There is no assumption of a persistent setting.
def selectedAt (answer : Nat → Bool) : Nat → Option SelectedContract :=
  nodePointRegistration selectorBase (nodeOptionalEntries answer)

def warmMembers (answer : Nat → Bool) : List Nat :=
  nodeBaseAddresses ++ (nodeOptionalEntries answer).map Prod.fst

theorem selectorExact (answer : Nat → Bool) (q : Nat) :
    selectedAt answer q = nodeFullRegistration selectorBase (nodeOptionalEntries answer) q :=
  registrationExact _ _ _

theorem selectorOptional (answer : Nat → Bool) :
    nodeSelectorCalls answer = (if answer 198 then [198, 2565, 152] else [198, 152]) ∧
    selectedAt answer 5 = (if answer 198 then some (.modExp (answer 2565)) else none) ∧
    selectedAt answer 9 = (if answer 152 then some .blake else none) := by
  cases a : answer 198 <;> cases b : answer 2565 <;> cases c : answer 152 <;>
    simp only [selectedAt, nodeSelectorCalls, nodeOptionalEntries, a, b, c] <;> decide

theorem selectorOther (answer : Nat → Bool) (q : Nat) (m : q ≠ 5) (b : q ≠ 9) :
    selectedAt answer q = selectorBase q := by
  cases a : answer 198 <;> cases c : answer 152 <;>
    simp [selectedAt, nodePointRegistration, nodeOptionalEntries, a, c, Ne.symm m, Ne.symm b]

-- The real Go enumeration is a map range. Its order is unspecified.
theorem selectorMembership (answer : Nat → Bool) (a : Nat) :
    (selectedAt answer a).isSome = true ↔ a ∈ warmMembers answer := by
  rw [selectorExact, registrationMember]
  by_cases h : a ∈ nodeBaseAddresses <;> simp [selectorBase, warmMembers, h]

theorem selectorWarmSet (answer : Nat → Bool) :
    (warmMembers answer).Nodup ∧
    (warmMembers answer).length = 9 + (if answer 198 then 1 else 0) +
      (if answer 152 then 1 else 0) ∧
    (warmMembers answer).all (fun q => decide (q < 0x10000)) = true := by
  cases a : answer 198 <;> cases b : answer 2565 <;> cases c : answer 152 <;>
    simp only [warmMembers, nodeOptionalEntries, a, b, c] <;> decide

theorem selectorReserved (answer : Nat → Bool) (a : Nat) (ok : (selectedAt answer a).isSome = true) :
    isReservedAddress a = true := by
  apply reservedCoversPrecompiles
  have mem := (selectorMembership answer a).mp ok
  exact of_decide_eq_true (List.all_eq_true.mp (selectorWarmSet answer).2.2 a mem)

theorem selectorCallsExact (calls : List ((Nat → Bool) × Nat)) :
    calls.map (fun p => (nodeSelectorCalls p.1, selectedAt p.1 p.2)) =
    calls.map (fun p => ((if p.1 198 then [198, 2565, 152] else [198, 152]),
      nodeFullRegistration selectorBase (nodeOptionalEntries p.1) p.2)) := by
  induction calls with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.map_cons, ih]
    simp only [(selectorOptional p.1).1, selectorExact]

def expectedSelection (a b c : Bool) : SelectorObservation :=
  let answer := fun id => if id = 198 then a else if id = 2565 then b else c
  let queries := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0x51, 255]
  ⟨a, b, c, nodeSelectorCalls answer, queries.filter (fun q => decide (q ∈ warmMembers answer)),
    queries.map (selectedAt answer)⟩

theorem observedSelections :
    observedSelectors =
      [expectedSelection false false false, expectedSelection true false false,
       expectedSelection false true false, expectedSelection true true false,
       expectedSelection false false true, expectedSelection true false true,
       expectedSelection false true true, expectedSelection true true true] := by
  decide

end Ghost.TxGate

#print axioms Ghost.TxGate.registrationExact
#print axioms Ghost.TxGate.registrationMember
#print axioms Ghost.TxGate.selectorExact
#print axioms Ghost.TxGate.selectorOptional
#print axioms Ghost.TxGate.selectorOther
#print axioms Ghost.TxGate.selectorMembership
#print axioms Ghost.TxGate.selectorWarmSet
#print axioms Ghost.TxGate.selectorReserved
#print axioms Ghost.TxGate.selectorCallsExact
#print axioms Ghost.TxGate.observedSelections
