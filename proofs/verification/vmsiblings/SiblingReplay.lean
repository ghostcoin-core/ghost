import SiblingLedger

namespace Ghost.VMSiblings

open Ghost.VMFlow
open Ghost.VMStateful (Request TargetState Frame Part Profile Walked Played walk play request entered clean)
open Ghost.VMShared (localOnly localWalk localPlay)
open Ghost.Rollback (Reference Account)
open Ghost.VMCalls (Work copyRun)

-- Both contracts exist throughout the execution epoch. Account and
-- code observations are stable. Each invocation can have different
-- calldata, gas, return regions and stack depths.
structure Env where
  p : Program
  target : TargetState
  b : Nat

def firstPeer (e : Env) : World := {warm := e.target.warm,slots := [clean (storage e.target)]}

def initial (e : Env) (budget : Nat) : Machine :=
  {start e.p budget with world := {(start e.p budget).world with
    slots := pack [clean e.p] (firstPeer e).slots}}

theorem cleanRead (p : Program) : readSlot p [clean p] = readSlot p [] :=
  VMStateful.readParked p [] []

theorem firstReady (e : Env) (budget : Nat) (small : budget < 2^63) :
    Ready e.p budget (initial e budget) (firstPeer e) := by
  have front : Front [clean e.p] := ⟨_,[],rfl⟩
  refine ⟨⟨.initial,VMMemory.newReady,rfl,small,?_,?_⟩,⟨_,[],rfl⟩,holds front _⟩ <;>
    simp [initial,start,pack,VMStateful.hidden,firstPeer,clean,cells,
      VMCalls.credits,VMCalls.reserves,VMCalls.Cell.pending,VMCalls.Cell.reserve]

theorem firstMatch {e : Env} {base guest : Account} {budget : Nat} {r : Reference}
    (caller : Mirror e.p e.p.context.address base (start e.p budget).world (view r))
    (peer : VMStateful.Local (storage e.target) e.b guest {warm := e.target.warm} (view r)) :
    Match e.p e.b e.target base guest (initial e budget).world (firstPeer e) (view r) := by
  have front : Front [clean e.p] := ⟨_,[],rfl⟩
  refine ⟨⟨?_,caller.warm,caller.transit,caller.counter,caller.logs,caller.size,caller.addresses⟩,
    ⟨?_,peer.warm,peer.transit⟩⟩
  · rw [caller.storage]
    simp only [contract,initial,packedRead front,cleanRead,start]
  · rw [peer.storage]
    simp only [contract,firstPeer,cleanRead]

structure Turn where
  before : Part
  peer : World
  child : Frame

def Turn.site (x : Turn) (e : Env) := request e.p e.target x.before.last
def Turn.current (x : Turn) (e : Env) := again (x.site e) x.peer x.child
def Turn.next (x : Turn) (e : Env) := nextPeer (x.site e) x.peer x.child
def Turn.work (x : Turn) (e : Env) := Work.pair x.before.body (effects (x.site e) x.child)

inductive Batch where
  | done (peer : World) (last : Frame)
  | more (turn : Turn) (rest : Batch)

def Batch.tail : Batch → Frame
  | .done _ f => f
  | .more _ rest => rest.tail

def Batch.side : Batch → World
  | .done w _ => w
  | .more _ rest => rest.side

def Batch.work (e : Env) : Batch → Work
  | .done _ f => f.body
  | .more x rest => .pair (x.work e) (work e rest)

def Batch.transaction (e : Env) (tr : Batch) := Work.scope (!tr.tail.halt.why.success) (tr.work e)

-- Each pair is a witness for the local steps preceding the call and
-- preceding the child's terminal instruction. The parent tail follows.
def replay (e : Env) (tail : Nat) : List (Nat × Nat) → Machine → World → Option Batch
  | [],s,w => (play e.p e.p.context.address false tail s).map (Batch.done w)
  | (n,m)::cuts,s,w => do
    let x ← walk e.p e.p.context.address false n s
    let d := request e.p e.target x.last
    if !(d.runnable && decide (d.b = e.b) && decide (d.value = 0)) then none else
      let f ← play d.child d.b d.ro m (startChild d w)
      let later ← replay e tail cuts (again d w f) (nextPeer d w f)
      some (.more ⟨x,w,f⟩ later)

structure Visit (e : Env) (budget : Nat) (s : Machine) (x : Turn) : Prop where
  prefixRun : Walked e.p e.p.context.address budget s x.before
  ready : Ready e.p budget x.before.last x.peer
  run : (x.site e).Entered
  address : (x.site e).b = e.b
  free : (x.site e).value = 0
  child : Done (x.site e) budget x.peer x.child
  executed : ∃ n, play (x.site e).child (x.site e).b (x.site e).ro n
    (startChild (x.site e) x.peer) = some x.child
  plain : localOnly x.before.body ∧ localOnly x.child.body

inductive Verified (e : Env) (budget : Nat) : Machine → World → Batch → Prop where
  | done {s : Machine} {w : World} {f : Frame}
      (ran : Played e.p e.p.context.address budget false s f) (plain : localOnly f.body) :
      Verified e budget s w (.done w f)
  | more {s : Machine} {x : Turn} {rest : Batch} (visit : Visit e budget s x)
      (tail : Verified e budget (x.current e) (x.next e) rest) :
      Verified e budget s x.peer (.more x rest)

variable {e : Env} {budget n : Nat} {s : Machine} {w : World} {tr : Batch} {cuts : List (Nat × Nat)}

theorem replayed (profile : Profile e.p) (ok : Ready e.p budget s w)
    (ran : replay e n cuts s w = some tr) : Verified e budget s w tr := by
  induction cuts generalizing s w tr with
  | nil =>
    obtain ⟨f,done,rfl⟩ := Option.map_eq_some_iff.mp ran
    exact .done (VMStateful.played profile ok.valid done).1 (localPlay done)
  | cons c cs ih =>
    obtain ⟨k,m⟩ := c
    obtain ⟨early,first,rest⟩ := Option.bind_eq_some_iff.mp ran
    let d := request e.p e.target early.last
    have head := (VMStateful.walked profile ok.valid first).1
    have ready : Ready d.p budget d.s w :=
      ⟨head.valid,ok.front,head.preserved.stored _ ok.parked⟩
    dsimp only at rest
    split at rest
    · contradiction
    next yes =>
      have checks : (d.runnable ∧ d.b = e.b) ∧ d.value = 0 := by
        simpa [d] using yes
      have run := entered checks.1.1
      obtain ⟨f,inner,last⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨tail,later,eq⟩ := Option.bind_eq_some_iff.mp last
      cases eq
      have child := (VMStateful.played run.profile (startReady ready run) inner).1
      have event : Visit e budget s ⟨early,w,f⟩ :=
        ⟨head,ready,run,checks.1.2,checks.2,child,⟨m,inner⟩,localWalk first,VMRevisions.flatChild inner⟩
      exact .more event (ih (readyAgain profile ready run child) later)

end Ghost.VMSiblings

#print axioms Ghost.VMSiblings.cleanRead
#print axioms Ghost.VMSiblings.firstReady
#print axioms Ghost.VMSiblings.firstMatch
#print axioms Ghost.VMSiblings.replayed
