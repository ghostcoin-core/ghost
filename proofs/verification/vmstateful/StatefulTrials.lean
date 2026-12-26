import StatefulReadback

namespace Ghost.VMStateful

open Ghost.VMFlow

structure Sample where
  balance : Nat
  words : List Nat
  warm : List Bool
  temp : List Nat
  deriving DecidableEq, Repr

structure Snapshot where
  parent : Sample
  child : Sample
  marked : Bool
  refund : Nat
  count : Nat
  deriving DecidableEq, Repr

structure Durable where
  balance : Nat
  words : List Nat
  other : Nat
  slots : List Nat
  deriving DecidableEq, Repr

structure Callback where
  call : Contact
  events : List Event
  deriving DecidableEq, Repr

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
  callback : Callback
  inner : Reason
  protection : Bool
  memory : List UInt8
  response : List UInt8
  entered : Snapshot
  exited : Snapshot
  final : Snapshot
  durable : Durable
  deriving DecidableEq, Repr

structure Trial where
  name : String
  code : List UInt8
  guest : List UInt8
  warm : Bool
  gas : Nat
  intrinsic : Nat
  cuts : Cuts
  events : List Event
  observed : Observed
  deriving Repr

def Trial.access (t : Trial) : List Intrinsic.Access :=
  if t.warm then [⟨addressLabel 22,[0]⟩,⟨0x1031,[1]⟩] else []

def Trial.offer (t : Trial) : GasFees.Offer := ⟨t.intrinsic+t.gas,20,4,7,0⟩

def Trial.program (t : Trial) : Program :=
  let p : Program := {
    code := t.code, initial := [(0,9),(1,7)],
    context := {
      coinbase := addressLabel 23, number := 257, firstLog := 1,
      transaction := 1, txIndex := 1, blockHash := 73},
    peers := [(0x1031,{balance := 41, code := t.guest})]}
  publicFrame p t.offer (addressLabel 21) (addressLabel 22) 77 817000 t.access

def Trial.target (t : Trial) : TargetState :=
  ⟨[(0,11),(1,13)],prewarmed 0x1031 t.access⟩

def Trial.request (t : Trial) (tr : Run) := VMStateful.request t.program t.target tr.first.last

def keys := [0,1,2]

def sample (p : Program) (w : World) (balance : Nat) : Sample :=
  ⟨balance,keys.map (readSlot p w.slots),keys.map fun k => decide (k ∈ w.warm),
    keys.map fun k => lookup k w.transient⟩

def snapshot (d : Request) (value : Nat) (caller callee : World) : Snapshot :=
  ⟨sample d.p caller (d.p.context.balance-value),sample d.child callee (d.peer.balance+value),
    decide (d.b ∈ caller.addresses),caller.counter,caller.logs.length⟩

def Durable.project (s : Snapshot) : Durable :=
  ⟨s.parent.balance,s.parent.words,s.child.balance,s.child.words⟩

def finalState (d : Request) (tr : Run) :=
  snapshot d (moved d tr) (parentWorld d tr) (childWorld d tr)

def summary (t : Trial) (tr : Run) : Observed :=
  let d := t.request tr
  let u := usage tr.last.halt
  let r := receipt t.offer 17000 tr.last.halt
  let pool := GasFees.returnGas t.offer u (GasFees.buy t.offer 4000101 800000).pool
  let payer := 4000101 - GasFees.prepay t.offer + GasFees.returnValue t.offer u
  let final := finalState d tr
  let sent := snapshot d d.value d.marked (initialSlots d)
  let kept := snapshot d (keptValue d tr.middle) (after d tr.middle) (keptWorld d tr.middle)
  ⟨tr.last.halt.why,u.left,u.counter,r.output,r.status,r.gas,r.cumulative,
    GasFees.remaining t.offer u,pool,payer,29 + GasFees.reward t.offer u,
    logs d tr,⟨exchange d tr.middle,tr.middle.events⟩,tr.middle.halt.why,tr.middle.protection,
    (resume d tr.middle).bytes,(resume d tr.middle).response,sent,kept,final,Durable.project final⟩

def Trial.admitted (t : Trial) : Bool :=
  let entry := accountEntry t.program t.access 62744 t.offer 4000101 800000
  decide (Intrinsic.payload (Intrinsic.measure [] t.access) ≤ Intrinsic.accountLimit) &&
  decide (t.intrinsic = initialCost t.program t.access 62744) &&
  decide (entry.verdict = .ready) && decide (entry.purchase.left = t.gas) &&
  decide (GasFees.gate t.offer 4000101 800000 = .ok)

def Trial.accepts (t : Trial) : Bool :=
  t.admitted && supported t.program && decide (t.program.code.length + 32 < 2^63) &&
    decide (t.gas < 2^63) && decide (t.events.length+t.observed.callback.events.length+97 ≤ t.gas)

def check (t : Trial) :=
  t.accepts && match replay t.program t.target t.gas t.cuts with
    | none => false
    | some tr => decide (parentEvents t.program tr = t.events ∧ summary t tr = t.observed)

structure Agrees (t : Trial) (tr : Run) : Prop where
  admitted : t.admitted
  ran : replay t.program t.target t.gas t.cuts = some tr
  execution : Checked (t.request tr) t.gas tr
  observations : parentEvents t.program tr = t.events ∧ summary t tr = t.observed
  settled : Settled (t.request tr) t.offer t.intrinsic 17000 800000 4000101 817000 tr

theorem canonical {t : Trial} (checked : check t) : ∃ tr, Agrees t tr := by
  simp only [check,Trial.accepts,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨entry,profile⟩,wide⟩,small⟩,_⟩,test⟩ := checked
  cases ran : replay t.program t.target t.gas t.cuts with
  | none => simp [ran] at test
  | some tr =>
    simp only [ran,decide_eq_true_eq] at test
    have valid := entry
    simp only [Trial.admitted,Bool.and_eq_true,decide_eq_true_eq] at valid
    have ready := (replayed ⟨wide,(supportExact _).mp profile⟩ small ran).1
    exact ⟨tr,entry,ran,ready,test,settle ready (GasFees.accepted.mp valid.2) rfl rfl (by decide)⟩

end Ghost.VMStateful

#print axioms Ghost.VMStateful.canonical
