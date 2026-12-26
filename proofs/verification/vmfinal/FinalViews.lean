import FinalAccount

namespace Ghost.VMFinal

open Ghost.VMFlow (World Program readSlot contract view start)
open Ghost.VMSiblings (Batch Env Verified initial firstPeer storage Match)
open Ghost.Rollback (Reference project validStart)
open Ghost.StateFinal (Account Writes Backend)
open Ghost.VMCalls (copyRun Work)

structure Images where
  parent : Writes
  peer : Writes
  deriving DecidableEq, Repr

structure Accounts where
  parent : Account
  peer : Account

structure Live (db : Accounts) (data : Images) : Prop where
  parent : Opened db.parent data.parent
  peer : Opened db.peer data.peer

def boot (data : Images) : Accounts :=
  ⟨StateFinal.fresh true (image data.parent),StateFinal.fresh true (image data.peer)⟩

theorem booted (data : Images) : Live (boot data) data := ⟨openImage _,openImage _⟩

def inputs (e : Env) : Images := ⟨e.p.initial,e.target.initial⟩

def advance (e : Env) (tr : Batch) : Images :=
  let work := tr.transaction e
  ⟨update e.p.context.address e.p.initial work,update e.b e.target.initial work⟩

def applyTx (source : Backend) (e : Env) (tr : Batch) (db : Accounts) (atEnd : Boundary) : Accounts :=
  let work := tr.transaction e
  ⟨close (finishAccount source e.p.context.address db.parent work) atEnd,
   close (finishAccount source e.b db.peer work) atEnd⟩

-- The storage-only projection starts after nonce and gas purchase. Their
-- ledger entries are unrelated to these two nonempty contract addresses.
def front (e : Env) : Rollback.Account := {balance := e.p.context.balance,code := 1}

def back (e : Env) : Rollback.Account := {balance := (VMFlow.visible e.p e.b).balance,code := 2}

def seed (e : Env) : Rollback.View where
  objects a :=
    if a = e.p.context.address then some {front e with storage := image e.p.initial}
    else if a = e.b then some {back e with storage := image e.target.initial}
    else none
  slots pair :=
    if pair.1 = e.p.context.address then decide (pair.2 ∈ e.p.warm)
    else if pair.1 = e.b then decide (pair.2 ∈ e.target.warm)
    else false
  warm a := decide (a ∈ e.p.prepared)
  logSize := e.p.context.firstLog

def before (e : Env) : Reference := ⟨{ledger := {view := seed e}},[],0⟩

def pending (e : Env) (tr : Batch) := copyRun (before e) (tr.transaction e)

variable {e : Env} {db : Accounts} {tr : Batch} {gas : Nat}

theorem beginViews (apart : e.p.context.address ≠ e.b) (gas : Nat) :
    Match e.p e.b e.target (front e) (back e)
      (initial e gas).world (firstPeer e) (view (before e)) := by
  apply VMSiblings.firstMatch
  · refine ⟨?_,?_,fun _ => rfl,rfl,rfl,rfl,fun _ => rfl⟩
    · simp only [before,view,seed,↓reduceIte,contract,start]
      rfl
    · intro key
      simp only [before,view,seed,↓reduceIte,start]
  · refine ⟨?_,?_,fun _ => rfl⟩
    · simp only [before,view,seed,Ne.symm apart,↓reduceIte,contract]
      rfl
    · intro key
      simp only [before,view,seed,Ne.symm apart,↓reduceIte]

abbrev Ran (e : Env) (gas : Nat) (tr : Batch) :=
  Verified e gas (initial e gas) (firstPeer e) tr

def parentRead (e : Env) (gas : Nat) (tr : Batch) :=
  readSlot e.p (tr.outcome (initial e gas)).slots

def peerRead (e : Env) (tr : Batch) :=
  readSlot (storage e.target) (tr.retained (firstPeer e)).slots

structure Execution (source : Backend) (e : Env) (gas : Nat) (tr : Batch) (db : Accounts) : Prop where
  vm : VMSiblings.Readback e (front e) (back e) (initial e gas) (firstPeer e) tr (before e)
    (project (pending e tr))
  parent : Linked e.p.context.address (front e) (before e) (pending e tr)
    (run source db.parent.cleared e.p.context.address db.parent.cells (tr.transaction e))
  peer : Linked e.b (back e) (before e) (pending e tr)
    (run source db.peer.cleared e.b db.peer.cells (tr.transaction e))
  written : parentRead e gas tr = image (advance e tr).parent ∧ peerRead e tr = image (advance e tr).peer
  live : ∀ atEnd, Live (applyTx source e tr db atEnd) (advance e tr)

theorem execute (source : Backend) (startState : Live db (inputs e)) (apart : e.p.context.address ≠ e.b)
    (ran : Ran e gas tr) : Execution source e gas tr db := by
  have ledger := ran.executed apart (validStart _ _) (r := before e) (fun _ => rfl) (beginViews apart gas)
  have ok : localOps (tr.transaction e) := family ran
  have caller : shows e.p.context.address (front e) (before e) db.parent.cells := by
    simp only [shows,before,view,seed,↓reduceIte,startState.parent.values,inputs]
  have other : shows e.b (back e) (before e) db.peer.cells := by
    simp only [shows,before,view,seed,Ne.symm apart,↓reduceIte,startState.peer.values,inputs]
  have one := linked source startState.parent.well.good caller ok
  have two := linked source startState.peer.well.good other ok
  refine ⟨ledger,one,two,⟨?_,?_⟩,fun atEnd => ⟨(startState.parent.updates source _ _).boundary atEnd,
    (startState.peer.updates source _ _).boundary atEnd⟩⟩
  · have eq := Option.some.inj (ledger.visible.parent.storage.symm.trans one.visible)
    exact (congrArg Rollback.Account.storage eq).trans (startState.parent.written source _ _)
  · have eq := Option.some.inj (ledger.visible.peer.storage.symm.trans two.visible)
    exact (congrArg Rollback.Account.storage eq).trans (startState.peer.written source _ _)

theorem reverted (e : Env) (tr : Batch) (failed : tr.tail.halt.why.success = false) :
    advance e tr = inputs e := by
  simp [advance,update,Batch.transaction,failed,writes,inputs]

theorem visible {source : Backend} (done : Execution source e gas tr db)
    (atEnd : Boundary) (read : Backend) (k : Nat) :
    let next := applyTx source e tr db atEnd
    StateFinal.get read next.parent k = parentRead e gas tr k ∧
    StateFinal.getCommitted read next.parent k = parentRead e gas tr k ∧
    StateFinal.get read next.peer k = peerRead e tr k ∧
    StateFinal.getCommitted read next.peer k = peerRead e tr k := by
  have a := (done.live atEnd).parent.getters read k
  have b := (done.live atEnd).peer.getters read k
  rw [done.written.1,done.written.2]
  exact ⟨a.1,a.2.1,b.1,b.2.1⟩

end Ghost.VMFinal

#print axioms Ghost.VMFinal.booted
#print axioms Ghost.VMFinal.beginViews
#print axioms Ghost.VMFinal.execute
#print axioms Ghost.VMFinal.reverted
#print axioms Ghost.VMFinal.visible
