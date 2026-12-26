import DeltaRules

namespace Ghost.PathRecovery

variable {before after : Storage} {slots : List Slot} {op : Operations}
variable {parent post : Image} {e : Entry} {xs ys : List Entry}

theorem slotStep (s : Slot) (post : Storage) : nodeSlot post s = put post s.key s.old := by
  by_cases empty : s.old = [] <;> simp [nodeSlot,empty]

theorem slotRestoration (d : SlotDelta before after slots) : nodeSlots after slots = before := by
  induction slots generalizing after with
  | nil =>
    exact funext (fun k => d.omitted k (by simp))
  | cons x xs ih =>
    apply ih
    constructor
    · exact fun s mem => d.supplied s (List.mem_cons_of_mem _ mem)
    · intro k absent
      rw [slotStep]
      by_cases same : k = x.key
      · simpa [put,same] using d.supplied x List.mem_cons_self
      · simpa [put,same] using d.omitted k (by simp [same,absent])

theorem erasedSlots (d : SlotDelta emptyStorage after slots) :
    slots.any (fun x => !x.old.isEmpty) = false := by
  simp only [List.any_eq_false]
  intro x member
  simp [d.supplied x member,emptyStorage]

theorem rowRestoration {p q : Option Account}
    (decodes : ∀ a, p = some a → a.slim ≠ [] ∧ op.decode a.slim = some (op.storage a.slots))
    (d : RowDelta p q e) : nodeRow op q e = .ok p := by
  have restored := slotRestoration d.storage
  cases p with
  | none =>
    have present := d.present rfl
    have wiped := erasedSlots d.storage
    change nodeSlots (contents q) e.slots = emptyStorage at restored
    simp [nodeRow,d.account,payload,nodeDelete,wiped,restored,present]
  | some a =>
    have ok := decodes a rfl
    change nodeSlots (contents q) e.slots = a.slots at restored
    simp [nodeRow,d.account,payload,ok,nodeUpdate,restored]

theorem orderedAfter {a : Address} (h : ordered (some a) xs) :
    ∀ e ∈ xs, a < e.address := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have less := h.1 a rfl
    intro e mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact less
    · exact Nat.lt_trans less (ih h.2.2 e rest)

theorem orderedUnique {low : Option Address} (h : ordered low xs) :
    (xs.map Entry.address).Nodup := by
  induction xs generalizing low with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2.2⟩
    intro present
    obtain ⟨e,mem,same⟩ := List.mem_map.mp present
    have lt := orderedAfter h.2.2 e mem
    exact (Nat.ne_of_lt lt) same.symm

theorem suffixDelta (d : Delta parent post (e :: xs)) (fresh : e.address ∉ xs.map Entry.address) :
    Delta parent (put post e.address (parent e.address)) xs := by
  constructor
  · intro x mem
    have different : x.address ≠ e.address :=
      fun same => fresh (List.mem_map.mpr ⟨x,mem,same⟩)
    simpa [put,different] using d.supplied x (List.mem_cons_of_mem _ mem)
  · intro a omitted
    by_cases same : a = e.address
    · simp [put,same]
    · simpa [put,same] using d.omitted a (by simp [same,omitted])

theorem restoreRows (well : valid op parent) (d : Delta parent post xs)
    (unique : (xs.map Entry.address).Nodup) : nodeRows op post xs = .ok parent := by
  induction xs generalizing post with
  | nil =>
    have eq : post = parent := funext (fun a => d.omitted a (by simp))
    rw [eq]
    rfl
  | cons e xs ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    have first := rowRestoration (well e.address) (d.supplied e List.mem_cons_self)
    simp only [nodeRows,first]
    exact ih (suffixDelta d unique.1) unique.2

theorem permutationDelta (d : Delta parent post xs) (perm : Iteration xs ys) :
    Delta parent post ys ∧ (ys.map Entry.address).Perm (xs.map Entry.address) := by
  obtain ⟨entries,order,accountPerm,slotPerm,rfl⟩ := perm
  have keys : ((entries.map (reindex order)).map Entry.address).Perm (xs.map Entry.address) := by
    rw [List.map_map]
    exact accountPerm.map Entry.address
  refine ⟨⟨?_,fun a absent => d.omitted a (fun yes => absent (keys.mem_iff.mpr yes))⟩,keys⟩
  intro x mem
  obtain ⟨e,inside,rfl⟩ := List.mem_map.mp mem
  have entry := d.supplied e (accountPerm.mem_iff.mp inside)
  have reorder := slotPerm e inside
  refine ⟨entry.account,entry.present,⟨?_,?_⟩⟩
  · exact fun slot yes => entry.storage.supplied slot (reorder.mem_iff.mp yes)
  · exact fun k absent => entry.storage.omitted k (fun yes => absent ((reorder.map Slot.key).mem_iff.mpr yes))

theorem sameIteration (xs : List Entry) : Iteration xs xs := by
  refine ⟨xs,Entry.slots,.refl _,fun _ _ => .refl _,?_⟩
  induction xs with
  | nil => rfl
  | cons e xs ih => simp only [List.map_cons,← ih]; rfl

theorem applyDelta (well : valid op parent) (d : Delta parent post xs)
    (order : ordered none xs) (perm : Iteration xs ys) (wanted : Root) :
    nodeApply op wanted post ys =
      if op.world parent ≠ wanted then .error .world else .ok parent := by
  obtain ⟨delta,keys⟩ := permutationDelta d perm
  have unique := keys.nodup_iff.mpr (orderedUnique order)
  simp [nodeApply,restoreRows well delta unique]

end Ghost.PathRecovery

#print axioms Ghost.PathRecovery.slotStep
#print axioms Ghost.PathRecovery.slotRestoration
#print axioms Ghost.PathRecovery.erasedSlots
#print axioms Ghost.PathRecovery.rowRestoration
#print axioms Ghost.PathRecovery.orderedAfter
#print axioms Ghost.PathRecovery.orderedUnique
#print axioms Ghost.PathRecovery.suffixDelta
#print axioms Ghost.PathRecovery.restoreRows
#print axioms Ghost.PathRecovery.permutationDelta
#print axioms Ghost.PathRecovery.sameIteration
#print axioms Ghost.PathRecovery.applyDelta
