import SiblingLogs
import RevisionDirty

namespace Ghost.VMSiblings

open Ghost.VMFlow
open Ghost.VMStateful (Callback Snapshot Durable sample exchange)
open Ghost.VMCalls (copyRun save)
open Ghost.VMShared (base passiveAccount)
open Ghost.Rollback (Reference Revision project)

structure Stamp where
  next : Nat
  live : List Revision
  size : Nat
  sender : Int
  caller : Int
  target : Int
  deriving DecidableEq

structure Call where
  interaction : Callback
  why : Reason
  protection : Bool
  memory : List UInt8
  response : List UInt8
  entered : Snapshot
  exited : Snapshot
  inner : Stamp
  outer : Stamp
  deriving DecidableEq

structure Observed where
  why : Reason
  left : Nat
  counter : Nat
  output : List UInt8
  status : Bool
  gas : Nat
  cumulative : Nat
  remaining : Nat
  pool : Nat
  payer : Nat
  beneficiary : Nat
  entries : List Log
  events : List Event
  calls : List Call
  final : Snapshot
  durable : Durable
  endState : Stamp
  deriving DecidableEq

structure Trial where
  name : String
  code : List UInt8
  guest : List UInt8
  warm : Bool
  gas : Nat
  intrinsic : Nat
  cuts : List (Nat × Nat)
  stop : Nat
  observed : Observed

structure Input where
  env : Env
  offer : GasFees.Offer
  admitted : Bool
  r : Reference

-- Reuse the public fixture, intrinsic admission, committed storage and
-- two-entry transaction prelude. These do not read any earlier trace,
-- event count or output, as proved by inputOnly for arbitrary templates.
def Trial.over (t : Trial) (layout : VMStateful.Trial) :=
  {layout with
    name := t.name, code := t.code, guest := t.guest, warm := t.warm
    gas := t.gas, intrinsic := t.intrinsic}

def Trial.setup (t : Trial) (layout : VMStateful.Trial) : Input :=
  let q := t.over layout
  ⟨⟨q.program,q.target,0x1031⟩,q.offer,q.admitted,VMRevisions.seed q⟩

def Trial.input (t : Trial) := t.setup VMStateful.ordinaryCalls[0]

theorem inputOnly (a b : Trial) (layout other : VMStateful.Trial)
    (code : a.code = b.code) (guest : a.guest = b.guest) (warm : a.warm = b.warm)
    (gas : a.gas = b.gas) (intrinsic : a.intrinsic = b.intrinsic) :
    a.setup layout = b.setup other := by
  cases a
  cases b
  cases code
  cases guest
  cases warm
  cases gas
  cases intrinsic
  rfl

def stamp (e : Env) (r : Reference) : Stamp :=
  let counts := r.current.ledger.dirties
  ⟨r.next,(project r).validRevisions,r.current.entries.length,counts e.p.context.sender,
    counts e.p.context.address,counts e.b⟩

def snapshot (e : Env) (parent peer : World) : Snapshot :=
  ⟨sample e.p parent base.balance, sample (storage e.target) peer passiveAccount.balance,
    decide (e.b ∈ parent.addresses),parent.counter,parent.logs.length⟩

def Turn.report (e : Env) (r : Reference) (x : Turn) : Call :=
  let d := x.site e
  let parent := x.current e
  ⟨⟨exchange d x.child,x.child.events⟩,x.child.halt.why,x.child.protection,parent.bytes,parent.response,
   snapshot e d.marked x.peer,snapshot e parent.world (x.next e),stamp e (save (x.charged e r)),
   stamp e (copyRun r (x.work e))⟩

def Batch.calls (e : Env) (r : Reference) : Batch → List Call
  | .done .. => []
  | .more x rest => x.report e r :: calls e (copyRun r (x.work e)) rest

def Trial.summary (t : Trial) (tr : Batch) : Observed :=
  let e := t.input.env
  let o := t.input.offer
  let r := t.input.r
  let h := tr.tail.halt
  let u := usage h
  let bill := receipt o 17000 h
  let pool := GasFees.returnGas o u (GasFees.buy o 4000101 800000).pool
  let payer := 4000101 - GasFees.prepay o + GasFees.returnValue o u
  let final := snapshot e (tr.outcome (initial e t.gas)) (tr.retained (firstPeer e))
  ⟨h.why,u.left,u.counter,bill.output,bill.status,bill.gas,bill.cumulative,GasFees.remaining o u,
    pool,payer,29 + GasFees.reward o u,tr.logs e,tr.events e,tr.calls e (save r),
    final,Durable.project final,stamp e (copyRun r (tr.transaction e))⟩

def Trial.ran (t : Trial) :=
  let e := t.input.env
  replay e t.stop t.cuts (initial e t.gas) (firstPeer e)

def check (t : Trial) :=
  t.input.admitted && supported t.input.env.p &&
  decide (t.code.length + 32 < 2^63) && decide (t.gas < 2^63) &&
  match t.ran with
  | none => false
  | some tr => decide (t.summary tr = t.observed)

end Ghost.VMSiblings

#print axioms Ghost.VMSiblings.inputOnly
