import AccountRules

namespace Ghost.AccountJournal

theorem readAt {α : Type} (m : Address → α) (a : Address) (v : α) : alter m a v a = v := by
  simp [alter]

theorem putBack {α : Type} (m : Address → α) (a : Address) (v old : α) (h : m a = old) :
    alter (alter m a v) a old = m := by
  funext x
  by_cases eq : x = a <;> simp [alter, eq, h]

theorem restoreAt (v : Values) (a : Address) (x old : Option Row) (h : v.rows a = old) :
    (v.put a x).put a old = v := by
  simp [Values.put, putBack v.rows a x old h]

theorem restoreCache (c : Cache) : nodeRestoreCache c {} = c := by
  obtain ⟨a,s,b,t⟩ := c
  cases a <;> cases s <;> cases b <;> cases t <;> rfl

theorem restoreReset (r : Row) :
    nodeRestoreRow (nodeReset r) r.obj r.marker.isSome r.cache = r := by
  obtain ⟨obj,marker,cache,pending,dirty⟩ := r
  cases marker <;> simp [nodeRestoreRow, nodeReset, nodeMarked, restoreCache]

theorem liveIff (v : Values) (a : Address) (r : Row) :
    nodeLive v a = some r ↔ v.rows a = some r ∧ r.obj.deleted = false := by
  simp [nodeLive, Option.filter_eq_some_iff]

theorem undoCounts (d : Address → Int) (e : Entry) :
    nodeCount (nodeCount d e 1) e (-1) = d := by
  cases affected : nodeAffected e with
  | none => simp [nodeCount, affected]
  | some a =>
    simp only [nodeCount, affected, readAt]
    apply putBack
    omega

-- Every earlier rewind is unchanged. This includes rewinds to entries
-- before the current sequence, even across a reset of a previously reset row.
structure Extension (before after : Journal) : Prop where
  bound : before.entries.length ≤ after.entries.length
  same : ∀ i ≤ before.entries.length, nodeRewind after i = nodeRewind before i

theorem Extension.refl (j : Journal) : Extension j j := ⟨Nat.le_refl _,fun _ _ => rfl⟩

theorem Extension.trans {j k m : Journal} (one : Extension j k) (two : Extension k m) :
    Extension j m :=
  ⟨Nat.le_trans one.bound two.bound,
   fun i le => (two.same i (Nat.le_trans le one.bound)).trans (one.same i le)⟩

theorem Extension.restore {j k : Journal} (h : Extension j k) :
    nodeRewind k j.entries.length = some j := by
  rw [h.same _ (Nat.le_refl _)]
  simp [nodeRewind]

theorem appendReversible (j : Journal) (e : Entry) (result : Values)
    (undo : nodeUndo result e = some j.values) :
    Extension j (nodeRecord j e result) := by
  have cancel : nodeReverse e ⟨result,nodeCount j.now.counts e 1⟩ = some j.now := by
    simp [nodeReverse, undo, undoCounts, Journal.values]
  refine ⟨by simp [nodeRecord], ?_⟩
  intro i le
  simp only [nodeRecord, nodeRewind, List.drop_append_of_le_length le,
    List.take_append_of_le_length le, List.foldrM_append, List.foldrM_cons]
  simp [cancel]

theorem createReversible (j : Journal) (a : Address) :
    Extension j (nodeCreate j a) := by
  unfold nodeCreate
  cases h : j.values.rows a with
  | none =>
    simp only [h]
    apply appendReversible
    exact congrArg some (restoreAt _ _ _ _ h)
  | some r =>
    simp only [h]
    apply appendReversible
    simp only [nodeUndo, show ∀ x, (j.values.put a x).rows a = x from
      fun x => readAt j.values.rows a x]
    simp [restoreReset, restoreAt _ _ _ _ h]

theorem ensureReversible (j : Journal) (a : Address) :
    Extension j (nodeEnsure j a) := by
  unfold nodeEnsure
  split
  · exact createReversible j a
  exact .refl _

theorem ensured (j : Journal) (a : Address) :
    ∃ r, nodeLive (nodeEnsure j a).values a = some r := by
  cases old : j.now.state.rows a with
  | none =>
    simp [nodeEnsure, nodeLive, old, nodeCreate, nodeRecord, Journal.values,
      Values.put, readAt]
  | some r =>
    cases deleted : r.obj.deleted <;>
      simp [nodeEnsure, nodeLive, old, nodeCreate, nodeReset, nodeRecord,
        Journal.values, Values.put, readAt,deleted]

end Ghost.AccountJournal

#print axioms Ghost.AccountJournal.readAt
#print axioms Ghost.AccountJournal.putBack
#print axioms Ghost.AccountJournal.restoreAt
#print axioms Ghost.AccountJournal.restoreCache
#print axioms Ghost.AccountJournal.restoreReset
#print axioms Ghost.AccountJournal.liveIff
#print axioms Ghost.AccountJournal.undoCounts
#print axioms Ghost.AccountJournal.Extension.refl
#print axioms Ghost.AccountJournal.Extension.trans
#print axioms Ghost.AccountJournal.Extension.restore
#print axioms Ghost.AccountJournal.appendReversible
#print axioms Ghost.AccountJournal.createReversible
#print axioms Ghost.AccountJournal.ensureReversible
#print axioms Ghost.AccountJournal.ensured
