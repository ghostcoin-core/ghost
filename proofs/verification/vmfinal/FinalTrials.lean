import FinalHistory

namespace Ghost.VMFinal

open Ghost.VMFlow (addressLabel Reason Event Log usage receipt)
open Ghost.VMStateful (Callback exchange)
open Ghost.StateFinal (Backend Account Table Writes nodeGet nodeCommitted)
open Ghost.VMCalls (Work)

def contracts (code guest : List UInt8) : Layout :=
  {code,guest,peer := 0x1031,funds := 41,
   context := {
     address := addressLabel 22,sender := addressLabel 21,balance := 77,
     coinbase := addressLabel 23,number := 257,gasLimit := 2500000,baseFee := 7,blockHash := 73}}

def first : Cursor :=
  ⟨⟨[(0,9),(1,7)],[(0,11),(1,13)]⟩,50000101,29,2500000,0,0,0⟩

def message (data : List UInt8) (warm : Bool) (limit : Nat) (cuts : List (Nat × Nat))
    (stop : Nat) (boundary : Boundary) : Message :=
  let access : List Intrinsic.Access := if warm then [⟨addressLabel 22,[0]⟩,⟨0x1031,[0]⟩] else []
  ⟨data,access,limit,20,4,cuts,stop,boundary⟩

structure SlotRead where
  latest : Nat
  original : Nat
  dirty : Option Nat
  pending : Option Nat
  deriving DecidableEq, Repr

structure Cache where
  waiting : Bool
  keys : List SlotRead
  deriving DecidableEq, Repr

structure Activity where
  stores : List Store
  journal : Writes
  exit : Cache
  settled : Cache
  next : Cache
  deriving DecidableEq, Repr

structure Observed where
  why : Reason
  gas : Nat
  left : Nat
  counter : Nat
  output : List UInt8
  status : Bool
  charged : Nat
  cumulative : Nat
  remaining : Nat
  pool : Nat
  payer : Nat
  beneficiary : Nat
  nonce : Nat
  logs : List Log
  events : List Event
  calls : List Callback
  parent : Activity
  peer : Activity
  deriving DecidableEq, Repr

def probe (source : Backend) (a : Account) : Cache :=
  ⟨a.waiting,[0,1,2].map fun k =>
    let z := a.cells k
    ⟨(nodeGet source a.cleared z).value,(nodeCommitted source a.cleared z).value,z.dirty,z.pending⟩⟩

def activity (source : Backend) (owner : Nat) (a : Account) (body : Work)
    (atEnd : Boundary) : Activity :=
  let records := run source a.cleared owner a.cells body
  let paid := finishAccount source owner a body
  ⟨records.stores,records.entries,probe source {a with cells := records.cells},
    probe source paid,probe source (close paid atEnd)⟩

def report (source : Backend) (p : Layout) (db : Accounts) (i : Item) : Observed :=
  let e := i.ctx p
  let h := i.trace.tail.halt
  let o := offer p i.msg
  let u := usage h
  let due := receipt o i.start.used h
  let s := i.after p
  let calls := i.trace.turns.map (fun x => (⟨exchange (x.site e) x.child,x.child.events⟩ : Callback))
  let body := i.trace.transaction e
  ⟨h.why,budget p i.start i.msg,u.left,u.counter,due.output,due.status,due.gas,due.cumulative,
    GasFees.remaining o u,s.pool,s.payer,s.beneficiary,s.index,i.trace.logs e,i.trace.events e,calls,
    activity source e.p.context.address db.parent body i.msg.boundary,
    activity source e.b db.peer body i.msg.boundary⟩

def reports (source : Backend) (p : Layout) : Accounts → List Item → List Observed
  | _,[] => []
  | db,i::rest => report source p db i :: reports source p (i.write source p db) rest

def compare (p : Layout) (s : Cursor) (xs : List Message) (seen : List Observed) : Bool :=
  match many p s xs with
  | none => false
  | some rows => decide (reports .trie p (boot s.images) rows = seen)

end Ghost.VMFinal
