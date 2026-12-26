import SiblingTrials

namespace Ghost.VMSiblings

open Ghost.VMFlow
open Ghost.VMStateful (Frame Snapshot Durable sampleFrom sampleWords isolate)
open Ghost.VMCalls (Work execute copyRun save nestedScopes)
open Ghost.VMShared (base passiveAccount)
open Ghost.Rollback (Reference View Database project validSave revert)
open Ghost.VMRevisions (Counted counted)

def inspect (e : Env) (v : View) : Snapshot :=
  ⟨sampleFrom v e.p.context.address,sampleFrom v e.b,v.warm e.b,v.refund,v.logSize-e.p.context.firstLog⟩

def probe (e : Env) (db : Database) : Stamp :=
  let counts := db.journal.ledger.dirties
  ⟨db.nextRevisionId,db.validRevisions,db.journal.entries.length,counts e.p.context.sender,
    counts e.p.context.address,counts e.b⟩

variable {e : Env} {budget : Nat} {s : Machine} {w : World} {x : Turn} {tr : Batch} {r : Reference}

theorem inspectMatch {a b : World} {v : View}
    (sync : Match e.p e.b e.target base passiveAccount a b v) :
    inspect e v = snapshot e a b := by
  rw [inspect,sampleWords (isolate sync.parent),sampleWords sync.peer,sync.parent.addresses,
    sync.parent.counter,sync.parent.size,Nat.add_sub_cancel_left]
  rfl

theorem Visit.charged (v : Visit e budget s x)
    (sync : Match e.p e.b e.target base passiveAccount s.world x.peer (view r)) :
    Match e.p e.b e.target base passiveAccount (x.site e).marked x.peer
      (view (save (x.charged e r))) := by
  have same := v.atSite sync
  rw [← v.address] at same ⊢
  exact ⟨mirrorAddress same.parent (x.site e).b,markedPeer (d := x.site e) same.peer⟩

-- The child enters immediately after the target warms in the parent.
-- The attempted edits are replayed in full before error handling.
structure Passage (e : Env) (x : Turn) (c : Call) (start charged entered tried resumed : Database) : Prop where
  before : execute start (.pair x.before.body (.edit (.address (x.site e).b))) = some charged
  saved : Rollback.snapshot charged = (charged.nextRevisionId,entered)
  child : execute entered x.child.body = some tried
  restore : (if x.child.halt.why.success then some tried else revert tried charged.nextRevisionId)
    = some resumed
  complete : execute start (x.work e) = some resumed
  inner : probe e entered = c.inner
  outer : probe e resumed = c.outer
  sent : inspect e entered.journal.ledger.view = c.entered
  returned : inspect e resumed.journal.ledger.view = c.exited
  chargedCounts : Counted charged.journal
  attemptedCounts : Counted tried.journal
  returnedCounts : Counted resumed.journal

theorem Visit.passage (v : Visit e budget s x)
    (sync : Match e.p e.b e.target base passiveAccount s.world x.peer (view r))
    (valid : Rollback.Valid r) (dirty : Counted r.current) :
    Passage e x (x.report e r) (project r) (project (x.charged e r))
      (project (save (x.charged e r))) (project (x.attempt e r)) (project (copyRun r (x.work e))) := by
  have head := nestedScopes r valid (.pair x.before.body (.edit (.address (x.site e).b)))
  have ok : Rollback.Valid (x.charged e r) := head.valid
  have start : Counted (x.charged e r).current := counted (s := project r) dirty head.run
  have middle := nestedScopes (save (x.charged e r)) (validSave _ ok) x.child.body
  have total := nestedScopes r valid (x.work e)
  refine ⟨head.run,VMCalls.snapshotProject _,middle.run,?_,total.run,rfl,rfl,
    inspectMatch (v.charged sync),inspectMatch (v.advance sync),start,
    counted (s := project (save (x.charged e r))) start middle.run,counted (s := project r) dirty total.run⟩
  rw [Turn.work,copyRun,dispatch v.run v.free]
  split
  · rfl
  · exact VMRevisions.undo ok x.child.body

inductive Follow (e : Env) : Database → Batch → List Call → Database → Prop where
  | done {a b : Database} {w : World} {f : Frame} (run : execute a f.body = some b) :
      Follow e a (.done w f) [] b
  | more {a b c d g h : Database} {x : Turn} {row : Call} {rest : Batch} {rows : List Call}
      (step : Passage e x row a b c d g) (later : Follow e g rest rows h) :
      Follow e a (.more x rest) (row :: rows) h

theorem Verified.samples (ran : Verified e budget s w tr)
    (sync : Match e.p e.b e.target base passiveAccount s.world w (view r))
    (valid : Rollback.Valid r) (dirty : Counted r.current) :
    Follow e (project r) tr (tr.calls e r) (project (copyRun r (tr.work e))) := by
  induction ran generalizing r with
  | done _ _ => exact .done (nestedScopes r valid _).run
  | @more s x rest v tail ih =>
    have first := v.passage sync valid dirty
    exact .more first (ih (v.advance sync) (nestedScopes r valid (x.work e)).valid first.returnedCounts)

end Ghost.VMSiblings

#print axioms Ghost.VMSiblings.inspectMatch
#print axioms Ghost.VMSiblings.Visit.charged
#print axioms Ghost.VMSiblings.Visit.passage
#print axioms Ghost.VMSiblings.Verified.samples
