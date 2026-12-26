import SiblingReplay

namespace Ghost.VMSiblings

open Ghost.VMFlow
open Ghost.VMStateful (otherWork Local)
open Ghost.VMCalls (copyRun save warm execute nestedScopes)
open Ghost.Rollback (Account Reference project Database)
open Ghost.VMRevisions (Counted counted)

variable {e : Env} {budget : Nat} {s : Machine} {w : World} {x : Turn} {tr : Batch}
  {base guest : Account} {r : Reference}

theorem Visit.atSite (v : Visit e budget s x)
    (sync : Match e.p e.b e.target base guest s.world x.peer (view r)) :
    Match e.p e.b e.target base guest x.before.last.world x.peer (view (copyRun r x.before.body)) := by
  have distinct : e.p.context.address ≠ e.b := by rw [← v.address]; exact v.run.distinct
  exact ⟨v.prefixRun.mirror sync.parent,sync.peer.preserve (otherWork r distinct v.prefixRun.edits)⟩

theorem Visit.advance (v : Visit e budget s x)
    (sync : Match e.p e.b e.target base guest s.world x.peer (view r)) :
    Match e.p e.b e.target base guest (x.current e).world (x.next e) (view (copyRun r (x.work e))) := by
  have seen := v.atSite sync
  rw [← v.address] at seen ⊢
  exact returned v.ready v.run v.free v.child seen

-- Constant balances and opaque code labels, but arbitrary storage keys
-- in both contracts, two access lists and one transaction refund counter.
theorem Verified.complete (ran : Verified e budget s w tr) (distinct : e.p.context.address ≠ e.b)
    (sync : Match e.p e.b e.target base guest s.world w (view r)) (success : tr.tail.halt.why.success) :
    Match e.p e.b e.target base guest tr.tail.halt.world tr.side (view (copyRun r (tr.work e))) := by
  induction ran generalizing r with
  | done tail _ =>
    exact ⟨tail.mirror sync.parent success,sync.peer.preserve (otherWork r distinct tail.edits)⟩
  | more v _ ih => exact ih (v.advance sync) success

def Batch.outcome (tr : Batch) (s : Machine) :=
  if tr.tail.halt.why.success then tr.tail.halt.world else s.world

def Batch.retained (tr : Batch) (w : World) := if tr.tail.halt.why.success then tr.side else w

theorem Verified.readback (ran : Verified e budget s w tr) (distinct : e.p.context.address ≠ e.b)
    (sync : Match e.p e.b e.target base guest s.world w (view r)) :
    Match e.p e.b e.target base guest (tr.outcome s) (tr.retained w)
      (view (copyRun r (tr.transaction e))) := by
  cases success : tr.tail.halt.why.success
  · simp only [Batch.transaction,Batch.outcome,Batch.retained,success,Bool.not_false,
      Bool.false_eq_true,copyRun,↓reduceIte]
    exact sync
  · have first : Match e.p e.b e.target base guest s.world w (view (save r)) := sync
    simp only [Batch.transaction,Batch.outcome,Batch.retained,success,Bool.not_true,
      Bool.false_eq_true,copyRun,↓reduceIte]
    exact ran.complete distinct first success

structure Readback (e : Env) (base guest : Account) (s : Machine) (w : World)
    (tr : Batch) (r : Reference) (db : Database) : Prop where
  executed : execute (project r) (tr.transaction e) = some db
  visible : Match e.p e.b e.target base guest (tr.outcome s) (tr.retained w) db.journal.ledger.view
  dirty : Counted db.journal
  restored : tr.tail.halt.why.success = false → db.journal = r.current ∧
    db.validRevisions = (project r).validRevisions

theorem Verified.executed (ran : Verified e budget s w tr) (distinct : e.p.context.address ≠ e.b)
    (valid : Rollback.Valid r) (dirty : Counted r.current)
    (sync : Match e.p e.b e.target base guest s.world w (view r)) :
    Readback e base guest s w tr r (project (copyRun r (tr.transaction e))) := by
  have result := (nestedScopes r valid (tr.transaction e)).run
  refine ⟨result,ran.readback distinct sync,counted (s := project r) dirty result,?_⟩
  intro failed
  rw [Batch.transaction,failed]
  exact ⟨rfl,rfl⟩

theorem Visit.failed (v : Visit e budget s x) (r : Reference)
    (failed : x.child.halt.why.success = false) :
    let before := copyRun r x.before.body
    let after := copyRun r (x.work e)
    after.current = (warm before (x.site e).site.args).current ∧
    after.live = before.live ∧ (view after).warm e.b = true ∧
    VMStateful.Other e.b (view before) (view after) := by
  simp only [Turn.work,copyRun,dispatch v.run v.free,failed,Bool.false_eq_true,↓reduceIte]
  refine ⟨rfl,rfl,?_,?_⟩
  · unfold view
    rw [VMRevisions.restore,VMCalls.warmView,← v.address]
    simp [VMStateful.Request.b,Rollback.put]
  · unfold view
    rw [VMRevisions.restore,VMCalls.warmView]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩

end Ghost.VMSiblings

#print axioms Ghost.VMSiblings.Visit.atSite
#print axioms Ghost.VMSiblings.Visit.advance
#print axioms Ghost.VMSiblings.Verified.complete
#print axioms Ghost.VMSiblings.Verified.readback
#print axioms Ghost.VMSiblings.Verified.executed
#print axioms Ghost.VMSiblings.Visit.failed
