import SharedJournal

namespace Ghost.VMShared

open Ghost.VMStateful (Request Run)
open Ghost.VMCalls (Work copyRun save warm)
open Ghost.Rollback (Reference Database Revision project Copy)

-- These match the unmodified revision counter and valid revision IDs
-- sampled in StateDB before control returns to the transaction processor.
structure Revisions where
  next : Nat
  ids : List Nat
  deriving DecidableEq, Repr

def revisions (db : Database) : Revisions :=
  ⟨db.nextRevisionId,db.validRevisions.map Revision.id⟩

def layout (r : Revisions) (parent nested : Bool) : Revisions :=
  ⟨r.next+2, r.ids ++ if parent then (if nested then [r.next,r.next+1] else [r.next]) else []⟩

def checkpoint (d : Request) (base payer : Rollback.Account) (r : Reference) (tr : Run) :=
  warm (copyRun (save r) (beginning d base payer tr)) d.site.args

variable {d : Request} {tr : Run} {base payer : Rollback.Account} {r : Reference}

theorem beforeSnapshot (one : SingleCall tr) (r : Reference) (d : Request) (base payer : Rollback.Account) :
    let t := checkpoint d base payer r tr
    t.live = (save r).live ∧ t.next = r.next+1 := by
  have plain : localOnly (beginning d base payer tr) := by
    refine Bool.and_eq_true_iff.mpr ⟨?_,one.early⟩
    unfold payment
    split <;> rfl
  exact noRevision (save r) plain

theorem childRevisions (run : Entered d) (one : SingleCall tr) (r : Reference)
    (base payer : Rollback.Account) :
    let t := checkpoint d base payer r tr
    let returned := copyRun (save r) (through d base payer tr)
    returned.live = (if tr.middle.halt.why.success then (save t).live else t.live) ∧
    returned.next = t.next + 1 := by
  dsimp only
  rw [through,invokeBody run]
  have done := noRevision (save (checkpoint d base payer r tr)) one.child
  cases success : tr.middle.halt.why.success with
  | true => exact done
  | false => exact ⟨rfl,done.2⟩

theorem finalRevisions (one : SingleCall tr) (r : Reference)
    (base payer : Rollback.Account) :
    let returned := copyRun (save r) (through d base payer tr)
    let final := copyRun r (transaction d base payer tr)
    final.live = (if tr.last.halt.why.success then returned.live else r.live) ∧
    final.next = returned.next := by
  have done := noRevision (copyRun (save r) (through d base payer tr)) one.later
  dsimp only
  rw [transaction]
  cases success : tr.last.halt.why.success with
  | true => exact done
  | false => exact ⟨rfl,done.2⟩

theorem revisionTrace (run : Entered d) (one : SingleCall tr) (r : Reference)
    (base payer : Rollback.Account) :
    let prior := revisions (project r)
    let entering := copyRun (save r) (into d base payer tr)
    let returned := copyRun (save r) (through d base payer tr)
    let final := copyRun r (transaction d base payer tr)
    revisions (project entering) = layout prior true true ∧
    revisions (project returned) = layout prior true tr.middle.halt.why.success ∧
    revisions (project final) = layout prior tr.last.halt.why.success tr.middle.halt.why.success := by
  let t := checkpoint d base payer r tr
  have sent : copyRun (save r) (into d base payer tr) = save t := rfl
  obtain ⟨live,next⟩ := beforeSnapshot one r d base payer
  obtain ⟨back,count⟩ := childRevisions run one r base payer
  obtain ⟨finished,last⟩ := finalRevisions (d := d) one r base payer
  dsimp only
  simp only [sent,revisions,project,layout,finished,last,back,count]
  cases tr.last.halt.why.success <;> cases tr.middle.halt.why.success <;>
    simp [save,t,live,next,Function.comp_def,Copy.pos]

end Ghost.VMShared

#print axioms Ghost.VMShared.beforeSnapshot
#print axioms Ghost.VMShared.childRevisions
#print axioms Ghost.VMShared.finalRevisions
#print axioms Ghost.VMShared.revisionTrace
