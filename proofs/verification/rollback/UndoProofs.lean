import Snapshot

namespace Ghost.Rollback

variable {α β : Type} [DecidableEq α]

theorem readPut (m : α → β) (k : α) (x : β) : put m k x k = x := by
  simp [put]

theorem putBack (m : α → β) (k : α) (x : β) : put (put m k x) k (m k) = m := by
  funext q
  by_cases h : q = k <;> simp [put, h]

theorem putOld (m : α → β) (k : α) (x old : β) (h : m k = old) :
    put (put m k x) k old = m := by rw [← h, putBack]

-- Every dirty count increment is canceled by exactly one decrement. This
-- holds even with earlier writes to the same address and a nonzero base.
theorem cancelRecord (j : Journal) (e : Entry) (v : View)
    (h : undo v e = j.ledger.view) : unrecord (record j e v).ledger e = j.ledger := by
  cases hd : dirtied e <;> simp [unrecord, record, h, hd, readPut, putBack]

theorem undoEdit (v : View) (x : Edit) (e : Entry) (w : View)
    (h : change v x = some (e, w)) : undo w e = v := by
  cases x with
  | create a =>
    cases ha : v.objects a <;> simp [change, ha] at h <;> rcases h with ⟨rfl, rfl⟩ <;>
      simp [undo, View.set, putOld _ _ _ _ ha]
  | destruct a | balance a _ | nonce a _ | code a _ =>
    cases ha : v.objects a <;> simp [change, accountEdit, ha] at h
    rcases h with ⟨rfl, rfl⟩
    simp [undo, View.modify, View.set, readPut, putOld _ _ _ _ ha]
  | storage a k y =>
    cases ha : v.objects a <;> simp [change, accountEdit, ha] at h
    rcases h with ⟨_, rfl, rfl⟩
    simp [undo, View.modify, View.set, readPut, putBack, putOld _ _ _ _ ha]
  | refund _ | touch _ =>
    simp [change] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | log _ _ =>
    simp [change] at h
    rcases h with ⟨rfl, rfl⟩
    simp [undo, readPut, putBack]
  | preimage k _ =>
    cases hp : v.preimages k <;> simp [change, hp] at h
    rcases h with ⟨rfl, rfl⟩
    simp [undo, putOld _ _ _ _ hp]
  | address a =>
    cases hp : v.warm a <;> simp [change, hp] at h
    rcases h with ⟨rfl, rfl⟩
    simp [undo, putOld _ _ _ _ hp]
  | slot a k =>
    cases hp : v.slots (a, k) <;> simp [change, hp] at h
    rcases h with ⟨rfl, rfl⟩
    simp [undo, putOld _ _ _ _ hp]
  | transient _ _ _ =>
    simp [change] at h
    rcases h with ⟨_, rfl, rfl⟩
    simp [undo, putBack]

def applyEdit (j : Journal) (x : Edit) : Journal :=
  match change j.ledger.view x with
  | none => j
  | some (e, w) => record j e w

theorem editLength (j : Journal) (x : Edit) :
    j.entries.length ≤ (applyEdit j x).entries.length := by
  unfold applyEdit
  split <;> simp [record]

-- The actual descending loop reads only in-range indices and agrees with
-- folding precisely the suffix after the requested journal index, in reverse.
theorem replayPrefix (xs : List Entry) (k i : Nat) (l : Ledger) (bound : i ≤ xs.length) :
    replayLoop xs k i l = some (((xs.take i).drop k).reverse.foldl unrecord l) := by
  induction i generalizing l with
  | zero => simp [replayLoop]
  | succ i ih =>
    have hi : i < xs.length := bound
    rw [replayLoop]
    split
    next h =>
      have sub : k ≤ (xs.take i).length := by
        rw [List.length_take_of_le (Nat.le_of_lt hi)]
        exact h
      rw [List.getElem?_eq_getElem hi, List.take_succ_eq_append_getElem hi,
        List.drop_append_of_le_length sub, List.reverse_append]
      exact ih (unrecord l xs[i]) (Nat.le_of_lt hi)
    next h =>
      have sub : (xs.take (i + 1)).length ≤ k := by
        rw [List.length_take_of_le bound]
        omega
      rw [List.drop_eq_nil_of_le sub]
      rfl

theorem rewindSuffix (j : Journal) (k : Nat) :
    rewind j k = ⟨(j.entries.drop k).reverse.foldl unrecord j.ledger, j.entries.take k⟩ := by
  simp [rewind, replayPrefix _ _ _ _ (Nat.le_refl _)]

theorem rewindEdit (j : Journal) (x : Edit) (k : Nat) (h : k ≤ j.entries.length) :
    rewind (applyEdit j x) k = rewind j k := by
  unfold applyEdit
  split
  · rfl
  next e w hx =>
    have hcancel := cancelRecord j e w (undoEdit j.ledger.view x e w hx)
    have added : (record j e w).entries = j.entries ++ [e] := rfl
    simp only [rewindSuffix, added, List.take_append_of_le_length h,
      List.drop_append_of_le_length h, List.reverse_append, (show [e].reverse = [e] from rfl),
      List.singleton_append, List.foldl_cons, hcancel]

theorem rewindHere (j : Journal) : rewind j j.entries.length = j := by
  simp [rewindSuffix]

theorem rewindBatch (xs : List Edit) (j : Journal) (k : Nat) (h : k ≤ j.entries.length) :
    rewind (xs.foldl applyEdit j) k = rewind j k := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (Nat.le_trans h (editLength j x)), rewindEdit j x k h]

theorem restoreBatch (xs : List Edit) (j : Journal) :
    rewind (xs.foldl applyEdit j) j.entries.length = j := by
  rw [rewindBatch xs j _ (Nat.le_refl _), rewindHere]

end Ghost.Rollback

#print axioms Ghost.Rollback.readPut
#print axioms Ghost.Rollback.putBack
#print axioms Ghost.Rollback.putOld
#print axioms Ghost.Rollback.cancelRecord
#print axioms Ghost.Rollback.undoEdit
#print axioms Ghost.Rollback.editLength
#print axioms Ghost.Rollback.replayPrefix
#print axioms Ghost.Rollback.rewindSuffix
#print axioms Ghost.Rollback.rewindEdit
#print axioms Ghost.Rollback.rewindHere
#print axioms Ghost.Rollback.rewindBatch
#print axioms Ghost.Rollback.restoreBatch
