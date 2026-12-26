import AccountReverse

namespace Ghost.AccountJournal

theorem setLive (v : Values) (a : Address) (r : Row) (o : Object)
    (active : o.deleted = false) :
    nodeLive (v.setObj a r o) a = some {r with obj := o} := by
  simp [nodeLive, Values.setObj, Values.put, readAt, active]

theorem putObject (v : Values) (a : Address) (r : Row) (o : Object)
    (found : v.rows a = some r) :
    (v.setObj a r o).setObj a {r with obj := o} r.obj = v :=
  restoreAt _ _ _ _ found

theorem setReversible (j : Journal) (a : Address) (n : Nat) (r : Row)
    (hit : nodeLive j.values a = some r) : Extension j (nodeSet j a n) := by
  obtain ⟨found,active⟩ := (liveIff _ _ _).mp hit
  simp only [nodeSet,hit,Option.getD_some]
  apply appendReversible
  have live := setLive j.values a r {r.obj with balance := n} active
  simp [nodeUndo,live]
  exact putObject _ _ r {r.obj with balance := n} found

theorem nonceReversible (j : Journal) (a : Address) (n : Nat) (r : Row)
    (hit : nodeLive j.values a = some r) : Extension j (nodeSetNonce j a n) := by
  obtain ⟨found,active⟩ := (liveIff _ _ _).mp hit
  simp only [nodeSetNonce,hit,Option.getD_some]
  apply appendReversible
  have live := setLive j.values a r {r.obj with nonce := n} active
  simp [nodeUndo,live]
  exact putObject _ _ r {r.obj with nonce := n} found

theorem destructReversible (j : Journal) (a : Address) (restricted : Bool) :
    Extension j (nodeDestruct j a restricted) := by
  cases hit : nodeLive j.values a with
  | none => simpa [nodeDestruct, hit] using Extension.refl j
  | some r =>
    obtain ⟨found,active⟩ := (liveIff _ _ _).mp hit
    simp only [nodeDestruct,hit]
    split
    · apply appendReversible
      have live := setLive j.values a r {r.obj with destructed := true, balance := 0} active
      simp only [nodeUndo,live,Option.some.injEq]
      exact putObject _ _ r {r.obj with destructed := true, balance := 0} found
    exact .refl _

theorem writable (j : Journal) (a : Address) (n : Nat) :
    Extension j (nodeSet (nodeEnsure j a) a n) ∧
    Extension j (nodeSetNonce (nodeEnsure j a) a n) := by
  obtain ⟨r,hit⟩ := ensured j a
  exact ⟨(ensureReversible j a).trans (setReversible _ _ _ r hit),
    (ensureReversible j a).trans (nonceReversible _ _ _ r hit)⟩

theorem addReversible (j : Journal) (a : Address) (n : Nat) :
    Extension j (nodeAdd j a n).journal := by
  unfold nodeAdd
  dsimp only
  split
  · split
    · exact (ensureReversible j a).trans (appendReversible _ (.touch a) _ rfl)
    exact ensureReversible j a
  exact (writable _ _ _).1

theorem writeReversible (w : Work) (op : Op) :
    Extension w.journal (nodeWrite w op).journal := by
  simp only [nodeWrite]
  cases op with
  | make a => exact createReversible _ _
  | set a n => exact (writable _ _ _).1
  | nonce a n => exact (writable _ _ _).2
  | add a n => exact addReversible _ _ _
  | sub a n =>
    simp only [nodeOp,nodeSub]
    split
    · exact ensureReversible _ _
    exact (writable _ _ _).1
  | destruct a => exact destructReversible _ _ _
  | restricted a => exact destructReversible _ _ _
  | refund n =>
    simp only [nodeOp]
    apply appendReversible
    rfl

def writes (w : Work) (ops : List Op) := ops.foldl nodeWrite w

theorem writesReversible (w : Work) (ops : List Op) :
    Extension w.journal (writes w ops).journal := by
  induction ops generalizing w with
  | nil => exact .refl _
  | cons op ops ih => exact (writeReversible w op).trans (ih _)

theorem rewindWrites (w : Work) (ops : List Op) :
    nodeRewind (writes w ops).journal w.journal.entries.length = some w.journal :=
  (writesReversible w ops).restore

-- The one extra dirty increment is deliberately outside the entries.
theorem extraIff (j : Journal) (op : Op) :
    (nodeOp j op).extra = 1 ↔ op = .add 3 0 ∧
      nodeEmpty ((nodeLive (nodeEnsure j 3).values 3).getD default).obj = true := by
  cases op <;> simp [nodeOp, nodeAdd, nodeSpecial]
  next a n =>
    by_cases same : a = 3 <;> by_cases zero : n = 0 <;> simp [same,zero]
    all_goals split <;> simp_all

theorem extraBound (w : Work) (op : Op) :
    (nodeWrite w op).extra = w.extra ∨ (nodeWrite w op).extra = w.extra + 1 := by
  cases op <;> simp [nodeWrite, nodeOp, nodeAdd]
  split
  · split
    · split <;> simp
    exact Or.inl rfl
  exact Or.inl rfl

end Ghost.AccountJournal

#print axioms Ghost.AccountJournal.setLive
#print axioms Ghost.AccountJournal.putObject
#print axioms Ghost.AccountJournal.setReversible
#print axioms Ghost.AccountJournal.nonceReversible
#print axioms Ghost.AccountJournal.destructReversible
#print axioms Ghost.AccountJournal.writable
#print axioms Ghost.AccountJournal.addReversible
#print axioms Ghost.AccountJournal.writeReversible
#print axioms Ghost.AccountJournal.writesReversible
#print axioms Ghost.AccountJournal.rewindWrites
#print axioms Ghost.AccountJournal.extraIff
#print axioms Ghost.AccountJournal.extraBound
