import StatefulTransfer

namespace Ghost.VMStateful

open Ghost.VMFlow
open Ghost.Rollback (Reference Account View project)
open Ghost.VMCalls (Work copyRun save warm)

def nested (d : Request) (base guest : Account) (f : Frame) : Work :=
  VMCalls.effects d.site.args (route d.p d.site) (childResult f.halt) (deliver d base guest) f.body

def keptValue (d : Request) (f : Frame) := if f.halt.why.success then d.value else 0
def keptWorld (d : Request) (f : Frame) := if f.halt.why.success then f.halt.world else initialSlots d

variable {d : Request} {r : Reference} {base guest : Account} {f : Frame} {budget : Nat}

theorem failedChild (valid : Rollback.Valid r) (run : d.Entered)
    (failed : f.halt.why.success = false) (base guest : Account) :
    ∃ db, VMCalls.execute (project r) (nested d base guest f) = some db ∧
      db.journal = (warm r d.site.args).current ∧ db.validRevisions = (project r).validRevisions ∧
      r.next < db.nextRevisionId ∧ db.journal.ledger.view.warm d.b = true := by
  have err : (childResult f.halt).result ≠ .success := fun h => by
    have success := (childCredit f).2.mp h
    rw [failed] at success
    contradiction
  obtain ⟨db,ran,held,retained,later⟩ := VMCalls.failed valid err d.frame d.site.args
    (deliver d base guest) f.body
  rw [nested,run.entered]
  refine ⟨db,ran,held,retained,later,?_⟩
  rw [held,VMCalls.warmView]
  simp [Request.b,Rollback.put]

theorem failedView (run : d.Entered) (failed : f.halt.why.success = false)
    (r : Reference) (base guest : Account) :
    view (copyRun r (nested d base guest f)) = view (warm r d.site.args) := by
  have err : (childResult f.halt).result ≠ .success := fun h => by
    have success := (childCredit f).2.mp h
    rw [failed] at success
    contradiction
  simp only [nested,run.entered,VMCalls.effects,VMCalls.snapshots,VMCalls.rollback,
    decide_eq_true err,↓reduceIte]
  rfl

theorem passedView (run : d.Entered) (success : f.halt.why.success)
    (r : Reference) (base guest : Account) :
    copyRun r (nested d base guest f) = copyRun (enterLedger d base guest r) f.body := by
  have yes := (childCredit f).2.mpr success
  simp only [nested,run.entered,VMCalls.effects,VMCalls.snapshots,VMCalls.rollback,
    yes,ne_eq,not_true_eq_false,decide_false,↓reduceIte]
  rfl

theorem resumeLedger (run : d.Entered) (child : ChildDone d budget f)
    (parent : Mirror d.p d.a base d.s.world (view r))
    (sibling : Local d.child d.b guest (initialSlots d) (view r)) :
    let v := view (copyRun r (nested d base guest f))
    Mirror d.p d.a (paidBase base (keptValue d f)) (after d f) v ∧
    Local d.child d.b (received guest (keptValue d f)) (keptWorld d f) v := by
  cases success : f.halt.why.success with
  | true =>
    obtain ⟨paid,entered⟩ := transfer run.distinct parent sibling
    have retained := child.mirror entered success
    have untouched := paid.preserve (otherWork _ (Ne.symm run.distinct) child.edits)
    simp only [keptValue,keptWorld,after,success,↓reduceIte,passedView run success]
    exact ⟨switchOut untouched retained,isolate retained⟩
  | false =>
    simp only [keptValue,keptWorld,after,success,Bool.false_eq_true,↓reduceIte,failedView run success,
      paidBase,received,Nat.sub_zero,Nat.add_zero]
    refine ⟨(switchIn parent sibling).1,sibling.preserve ?_⟩
    unfold view
    rw [VMCalls.warmView]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩

-- The frame around the nested call runs in one enclosing snapshot.
-- Reverting that snapshot also discards a previously successful child.
def body (d : Request) (base guest : Account) (before : Part) (f tail : Frame) :=
  Work.pair before.body (.pair (nested d base guest f) tail.body)

def transaction (d : Request) (base guest : Account) (before : Part) (f tail : Frame) :=
  Work.scope (!tail.halt.why.success) (body d base guest before f tail)

structure Readback (d : Request) (base guest : Account) (budget : Nat)
    (r : Reference) (f tail : Frame) (db : Rollback.Database) : Prop where
  reverted : tail.halt.why.success = false → db.journal = r.current ∧
    db.validRevisions = (project r).validRevisions ∧ r.next < db.nextRevisionId
  retained : tail.halt.why.success →
    Mirror d.p d.a (paidBase base (keptValue d f)) tail.halt.world db.journal.ledger.view ∧
    Local d.child d.b (received guest (keptValue d f)) (keptWorld d f) db.journal.ledger.view
  parent : Mirror d.p d.a (paidBase base (if tail.halt.why.success then keptValue d f else 0))
    (if tail.halt.why.success then tail.halt.world else (start d.p budget).world) db.journal.ledger.view
  child : Local d.child d.b (received guest (if tail.halt.why.success then keptValue d f else 0))
    (if tail.halt.why.success then keptWorld d f else initialSlots d) db.journal.ledger.view

theorem dualReadback {before : Part} {tail : Frame}
    (valid : Rollback.Valid r) (parent : Mirror d.p d.a base (start d.p budget).world (view r))
    (sibling : Local d.child d.b guest (initialSlots d) (view r))
    (early : Walked d.p d.a budget (start d.p budget) before) (cut : before.last = d.s)
    (run : d.Entered) (child : ChildDone d budget f)
    (later : Played d.p d.a budget false (resume d f) tail) :
    ∃ db, VMCalls.execute (project r) (transaction d base guest before f tail) = some db ∧
      Readback d base guest budget r f tail db := by
  cases success : tail.halt.why.success with
  | false =>
    obtain ⟨db,ran,back,rev,later⟩ := VMCalls.restoreParent r valid (body d base guest before f tail)
    refine ⟨db,by simp only [transaction,success,Bool.not_false]; exact ran,
      fun _ => ⟨back,rev,later⟩,fun h => by simp [success] at h,?_,?_⟩
    · simp only [back,success,Bool.false_eq_true,↓reduceIte,paidBase,Nat.sub_zero]
      exact parent
    · simp only [back,success,Bool.false_eq_true,↓reduceIte,received,Nat.add_zero]
      exact sibling
  | true =>
    have head := early.mirror (r := save r) parent
    rw [cut] at head
    have untouched := sibling.preserve (otherWork (save r) run.distinct early.edits)
    obtain ⟨caller,guestNow⟩ := resumeLedger run child head untouched
    have complete := later.mirror caller success
    have stable := guestNow.preserve (otherWork _ run.distinct later.edits)
    have endState := VMCalls.nestedScopes r valid (.scope false (body d base guest before f tail))
    refine ⟨_,by simp only [transaction,success,Bool.not_true]; exact endState.run,
      fun h => by simp [success] at h,fun _ => ⟨complete,stable⟩,?_,?_⟩
    · rw [if_pos success,if_pos success]
      exact complete
    · rw [if_pos success,if_pos success]
      exact stable

end Ghost.VMStateful

#print axioms Ghost.VMStateful.failedChild
#print axioms Ghost.VMStateful.failedView
#print axioms Ghost.VMStateful.passedView
#print axioms Ghost.VMStateful.resumeLedger
#print axioms Ghost.VMStateful.dualReadback
