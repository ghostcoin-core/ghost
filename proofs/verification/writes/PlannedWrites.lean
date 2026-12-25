import PairedPaths

namespace Ghost.Writes.Paired

-- Slots are logical (level, index) pairs. The storage encoding assumption
-- is that distinct slots of the index do not alias one another or the
-- other leaf, count and index keys scheduled in the same transaction.
abbrev Slot := Nat × Nat
abbrev Edit (α : Type) := Slot × α
variable {α : Type}

def keys (xs : List (Edit α)) := xs.map Prod.fst

def remember (seen : List Slot) (q : Slot) :=
  if q ∈ seen then seen else seen ++ [q]

-- s.set appends to s.order only on the first write to a slot. Its map
-- always keeps the most recently planned value.
def order (seen : List Slot) (xs : List (Edit α)) :=
  (keys xs).foldl remember seen

def value (q : Slot) (init : α) (xs : List (Edit α)) :=
  xs.foldl (fun v e => if q = e.1 then e.2 else v) init

theorem orderAppend (seen : List Slot) (xs ys : List (Edit α)) :
    order seen (xs ++ ys) = order (order seen xs) ys := by
  simp only [order, keys, List.map_append, List.foldl_append]

theorem valueAppend (q : Slot) (v : α) (xs ys : List (Edit α)) :
    value q v (xs ++ ys) = value q (value q v xs) ys := by
  simp only [value, List.foldl_append]

theorem remembered (q : Slot) (seen : List Slot) (xs : List (Edit α)) :
    q ∈ order seen xs ↔ q ∈ seen ∨ q ∈ keys xs := by
  induction xs generalizing seen with
  | nil => simp [order, keys]
  | cons x xs ih =>
    change q ∈ order (remember seen x.1) xs ↔ _
    rw [ih]
    have ins : q ∈ remember seen x.1 ↔ q ∈ seen ∨ q = x.1 := by
      unfold remember
      split
      · next h =>
        constructor
        · exact Or.inl
        · rintro (m|rfl)
          · exact m
          · exact h
      · simp
    rw [ins, or_assoc]
    simp only [keys, List.map_cons, List.mem_cons]

theorem noReorder (seen : List Slot) (xs : List (Edit α))
    (old : ∀ q ∈ keys xs, q ∈ seen) : order seen xs = seen := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change order (remember seen x.1) xs = _
    have h := old x.1 (by simp [keys])
    rw [remember, if_pos h]
    exact ih (fun q m => old q (List.mem_cons_of_mem _ m))

theorem overwritten (q : Slot) (xs : List (Edit α)) (hit : q ∈ keys xs) (v w : α) :
    value q v xs = value q w xs := by
  induction xs generalizing v w with
  | nil => simp [keys] at hit
  | cons x xs ih =>
    simp only [keys, List.map_cons, List.mem_cons] at hit
    simp only [value, List.foldl_cons]
    rcases hit with h|h
    · simp only [if_pos h]
    · exact ih h _ _

theorem untouched (q : Slot) (xs : List (Edit α)) (miss : q ∉ keys xs) (v : α) :
    value q v xs = v := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    simp only [keys, List.map_cons, List.mem_cons, not_or] at miss
    change value q (if q = x.1 then x.2 else v) xs = v
    rw [if_neg miss.1]
    exact ih miss.2 v

-- Replace the overwritten suffix of the first path with the final common
-- path, and emit the disjoint pending branch last. This works with any
-- previous writes (including pending edits for the leaf fields and count).
theorem moveShared (low old added final : List (Edit α))
    (same : keys old = keys final)
    (disjoint : ∀ q ∈ keys final, q ∉ keys added) :
    (∀ seen, order seen (low ++ old ++ added ++ final) =
             order seen (low ++ final ++ added)) ∧
    (∀ q v, value q v (low ++ old ++ added ++ final) =
            value q v (low ++ final ++ added)) := by
  constructor
  · intro seen
    rw [orderAppend, noReorder]
    · simp only [order, keys, List.map_append, List.foldl_append]
      unfold keys at same
      rw [same]
    · intro q hit
      apply (remembered q _ _).mpr
      right
      simp only [keys, List.map_append, List.mem_append] at *
      exact .inl (.inr (same.symm ▸ hit))
  · intro q v
    simp only [valueAppend]
    by_cases h : q ∈ keys final
    · simp only [untouched q added (disjoint q h)]
      exact overwritten q final h _ _
    · have m : q ∉ keys old := by rwa [same]
      simp only [untouched q old m, untouched q final h]

end Ghost.Writes.Paired

#print axioms Ghost.Writes.Paired.orderAppend
#print axioms Ghost.Writes.Paired.valueAppend
#print axioms Ghost.Writes.Paired.remembered
#print axioms Ghost.Writes.Paired.noReorder
#print axioms Ghost.Writes.Paired.overwritten
#print axioms Ghost.Writes.Paired.untouched
#print axioms Ghost.Writes.Paired.moveShared
