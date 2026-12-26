import RevisionPayment

namespace Ghost.VMRevisions

open Ghost.VMStateful (Request Run through into transaction deliver)
open Ghost.VMShared (base passiveAccount)
open Ghost.VMCalls (Work save copyRun nestedScopes execute snapshotProject warm)
open Ghost.Rollback (Reference Database project validSave revert Valid)

variable {d : Request} {r : Reference} {tr : Run}

-- Discharge a direct call to the journal's search and reverse loop.
-- This remains true even when a live child revision follows the target.
theorem undo (valid : Valid r) (body : Work) :
    let after := copyRun (save r) body
    revert (project after) r.next = some (project (restore r after.next)) := by
  have done := (nestedScopes (save r) (validSave r valid) body).run
  have result := (nestedScopes r valid (.scope true body)).run
  simp only [execute,snapshotProject,done,Option.bind_some,↓reduceIte] at result
  exact result

def chargeWork (d : Request) (tr : Run) :=
  Work.pair tr.first.body (.edit (.address d.b))

theorem validCharge (d : Request) (tr : Run) (valid : Valid r) : Valid (charged d r tr) :=
  (nestedScopes (save r) (validSave _ valid) (chargeWork d tr)).valid

theorem validEntry (d : Request) (tr : Run) (valid : Valid r) : Valid (entered d r tr) :=
  (nestedScopes (save (charged d r tr)) (validSave _ (validCharge d tr valid))
    (deliver d base passiveAccount)).valid

theorem undoChild (run : d.Entered) (valid : Valid r) (tr : Run) :
    (if tr.middle.halt.why.success then some (project (attempt d r tr))
      else revert (project (attempt d r tr)) (charged d r tr).next) = some (project (back d r tr)) := by
  rw [dispatched run]
  split
  · rfl
  · exact undo (validCharge d tr valid) (.pair (deliver d base passiveAccount) tr.middle.body)

theorem undoParent (d : Request) (valid : Valid r) (tr : Run) :
    (if tr.last.halt.why.success then some (project (ending d r tr))
      else revert (project (ending d r tr)) r.next) = some (project (completed d r tr)) := by
  rw [finished]
  split
  · rfl
  · exact undo valid (.pair (through d base passiveAccount tr) tr.last.body)

-- Each observation comes from the preceding database operation. In
-- particular, both rollbacks run against the attempted edit sequence,
-- before any failed-frame effects have been discarded.
structure Executed (d : Request) (r : Reference) (tr : Run)
    (a b c e f g h : Database) : Prop where
  first : Rollback.snapshot (project r) = (r.next,a)
  debit : execute a (chargeWork d tr) = some b
  delivery : execute b (.scope false (deliver d base passiveAccount)) = some c
  edits : execute c tr.middle.body = some e
  inner : (if tr.middle.halt.why.success then some e else revert e b.nextRevisionId) = some f
  tail : execute f tr.last.body = some g
  outer : (if tr.last.halt.why.success then some g else revert g r.next) = some h
  whole : execute (project r) (transaction d base passiveAccount tr.first tr.middle tr.last) = some h
  agreement : series d r tr =
    ⟨snapshot d a,snapshot d b,snapshot d c,snapshot d e,snapshot d f,snapshot d g,snapshot d h⟩

theorem executeTrace (run : d.Entered) (valid : Valid r) (tr : Run) :
    Executed d r tr (project (save r)) (project (charged d r tr)) (project (entered d r tr))
      (project (attempt d r tr)) (project (back d r tr)) (project (ending d r tr))
      (project (completed d r tr)) := by
  have saved := validSave r valid
  have retained := (nestedScopes (save r) saved (through d base passiveAccount tr)).valid
  exact ⟨snapshotProject r,(nestedScopes (save r) saved (chargeWork d tr)).run,
    (nestedScopes _ (validCharge d tr valid) (.scope false (deliver d base passiveAccount))).run,
    (nestedScopes _ (validEntry d tr valid) tr.middle.body).run,
    undoChild run valid tr,(nestedScopes _ retained tr.last.body).run,undoParent d valid tr,
    (nestedScopes r valid _).run,rfl⟩

theorem bothRestored (run : d.Entered) (valid : Valid r)
    (child : tr.middle.halt.why.success = false) (parent : tr.last.halt.why.success = false) :
    revert (project (attempt d r tr)) (charged d r tr).next = some (project (back d r tr)) ∧
    (back d r tr).current = (charged d r tr).current ∧
    revert (project (ending d r tr)) r.next = some (project (completed d r tr)) ∧
    (completed d r tr).current = r.current := by
  have inside := undoChild run valid tr
  have outside := undoParent d valid tr
  simp only [child,Bool.false_eq_true,↓reduceIte] at inside
  simp only [parent,Bool.false_eq_true,↓reduceIte] at outside
  refine ⟨inside,?_,outside,?_⟩
  · rw [dispatched run,child]; rfl
  · rw [finished,parent]; rfl

end Ghost.VMRevisions

#print axioms Ghost.VMRevisions.undo
#print axioms Ghost.VMRevisions.validCharge
#print axioms Ghost.VMRevisions.validEntry
#print axioms Ghost.VMRevisions.undoChild
#print axioms Ghost.VMRevisions.undoParent
#print axioms Ghost.VMRevisions.executeTrace
#print axioms Ghost.VMRevisions.bothRestored
