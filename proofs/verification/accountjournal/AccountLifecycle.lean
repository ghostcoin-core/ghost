import AccountHistory

namespace Ghost.AccountJournal

theorem newAccount (j : Journal) (a : Address) (absent : j.values.rows a = none) :
    nodeLive (nodeCreate j a).values a = some {obj := {created := true}} ∧
    (nodeCreate j a).entries = j.entries ++ [.create a] := by
  simp only [nodeCreate,absent]
  simp [nodeRecord,Journal.values,nodeLive,Values.put,readAt]

theorem replacedAccount (j : Journal) (a : Address) (r : Row)
    (old : j.values.rows a = some r) :
    nodeLive (nodeCreate j a).values a = some (nodeReset r) ∧
    (nodeCreate j a).entries = j.entries ++ [.reset a r.obj r.marker.isSome r.cache] ∧
    (nodeReset r).marker = (if r.marker.isSome then r.marker else some r.obj.origin) ∧
    (nodeReset r).obj.balance = (if r.obj.deleted then 0 else r.obj.balance) ∧
    (nodeReset r).obj.created = true ∧ (nodeReset r).obj.nonce = 0 ∧ (nodeReset r).cache = {} := by
  simp only [nodeCreate,old]
  cases h : r.obj.deleted <;>
    simp [nodeRecord,Journal.values,nodeLive,Values.put,readAt,nodeReset,nodeMarked,h]

-- GetOrNew uses resetObjectChange for a deleted object. The replacement
-- starts from zero regardless of any amount left in the deleted row.
theorem resurrect (w : Work) (a : Address) (r : Row)
    (old : w.journal.values.rows a = some r) (deleted : r.obj.deleted = true) :
    let j := nodeEnsure w.journal a
    nodeLive w.journal.values a = none ∧ nodeLive j.values a = some (nodeReset r) ∧
    nodeBalance j.values a = 0 ∧
    j.entries = w.journal.entries ++ [.reset a r.obj r.marker.isSome r.cache] ∧
    nodeRewind j w.journal.entries.length = some w.journal := by
  have gone : nodeLive w.journal.values a = none := by simp [nodeLive,old,deleted]
  obtain ⟨live,entry,_,balance,_⟩ := replacedAccount _ _ _ old
  have created := (createReversible w.journal a).restore
  simp [nodeEnsure,gone,live,entry,nodeBalance,balance,deleted,created]

theorem finalAt (w : Work) (prune : Bool) (a : Address) :
    (nodeFinal w prune).journal.values.rows a =
      if nodeDirty w a = 0 then w.journal.values.rows a else
        (w.journal.values.rows a).map fun r => nodeFinishRow r prune := by
  unfold nodeFinal
  dsimp only
  split <;> rfl

theorem finalDeleted (w : Work) (prune : Bool) (a : Address) (r : Row)
    (old : w.journal.values.rows a = some r) (dirty : nodeDirty w a ≠ 0)
    (remove : r.obj.destructed = true ∨ (prune = true ∧ nodeEmpty r.obj = true)) :
    let v := (nodeFinal w prune).journal.values
    v.rows a = some {
      obj := {r.obj with deleted := true, created := false},
      marker := nodeMarked r, cache := {}, pending := true, dirty := true} ∧
    nodeLive v a = none ∧ nodeBalance v a = 0 := by
  simp [nodeBalance,nodeLive,finalAt,dirty,old,nodeFinishRow,remove]
  <;> rfl

theorem finalKept (w : Work) (prune : Bool) (a : Address) (r : Row)
    (live : nodeLive w.journal.values a = some r) (dirty : nodeDirty w a ≠ 0)
    (keep : r.obj.destructed = false ∧ (prune = false ∨ nodeEmpty r.obj = false)) :
    nodeLive (nodeFinal w prune).journal.values a =
      some {r with obj := {r.obj with created := false}, pending := true, dirty := true} := by
  obtain ⟨old,active⟩ := (liveIff _ _ _).mp live
  rcases keep with ⟨x,y | y⟩ <;> simp [nodeLive,finalAt,dirty,old,nodeFinishRow,x,y,active]

theorem destructed (w : Work) (a : Address) (r : Row)
    (live : nodeLive w.journal.values a = some r) :
    let after := nodeWrite w (.destruct a)
    nodeLive after.journal.values a =
      some {r with obj := {r.obj with destructed := true,balance := 0}} ∧
    nodeDirty after a = nodeDirty w a + 1 ∧
    (nodeWrite w (.restricted a) = if r.obj.created then after else w) := by
  obtain ⟨_,active⟩ := (liveIff _ _ _).mp live
  have set := setLive w.journal.values a r {r.obj with destructed := true,balance := 0} active
  refine ⟨?_,?_,?_⟩
  · simp only [nodeWrite,nodeOp,nodeDestruct,live]
    exact set
  · simp only [nodeWrite,nodeOp,nodeDestruct,live]
    simp [nodeDirty, nodeRecord, nodeCount, nodeAffected, readAt]
    <;> omega
  · cases created : r.obj.created <;> simp [nodeWrite,nodeOp,nodeDestruct,live,created]

theorem destructFinal (w : Work) (a : Address) (r : Row) (prune : Bool)
    (live : nodeLive w.journal.values a = some r) (ok : 0 ≤ nodeDirty w a) :
    let after := nodeFinal (nodeWrite w (.destruct a)) prune
    nodeLive after.journal.values a = none ∧
    nodeBalance (nodeEnsure after.journal a).values a = 0 ∧
    nodeRewind (nodeEnsure after.journal a) after.journal.entries.length = some after.journal := by
  obtain ⟨seen,count,_⟩ := destructed w a r live
  have old := ((liveIff _ _ _).mp seen).1
  obtain ⟨gone,missing,_⟩ := finalDeleted _ prune _ _ old (by omega) (Or.inl rfl)
  obtain ⟨_,_,zero,_,restored⟩ := resurrect _ _ _ gone rfl
  exact ⟨missing,zero,restored⟩

theorem finalInvalidates (s : DB) (prune : Bool) (id : Nat) :
    (nodeStep s (.finalise prune)).bind (fun after => nodeRevert after id) = none := by
  exact absentId ⟨nodeFinal s.current prune,[],s.nextId⟩ id (by simp)

end Ghost.AccountJournal

#print axioms Ghost.AccountJournal.newAccount
#print axioms Ghost.AccountJournal.replacedAccount
#print axioms Ghost.AccountJournal.resurrect
#print axioms Ghost.AccountJournal.finalAt
#print axioms Ghost.AccountJournal.finalDeleted
#print axioms Ghost.AccountJournal.finalKept
#print axioms Ghost.AccountJournal.destructed
#print axioms Ghost.AccountJournal.destructFinal
#print axioms Ghost.AccountJournal.finalInvalidates
