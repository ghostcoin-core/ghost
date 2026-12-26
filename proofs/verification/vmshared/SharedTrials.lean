import SharedFees
import StatefulInspect

namespace Ghost.VMShared

open Ghost.VMFlow
open Ghost.VMStateful (Request Run Cuts parentEvents Sample Snapshot Durable sample parentWorld)

structure Scope where
  address : Nat
  caller : Nat
  amount : Nat
  code : Nat
  deriving DecidableEq, Repr

structure Probe where
  payer : Nat
  revisions : Revisions
  deriving DecidableEq, Repr

structure Output where
  report : VMStateful.Observed
  scope : Scope
  prior : Probe
  entering : Probe
  returned : Probe
  last : Probe
  deriving DecidableEq, Repr

structure Trial where
  name : String
  code : List UInt8
  guest : List UInt8
  amount : Nat
  warm : Bool
  gas : Nat
  intrinsic : Nat
  cuts : Cuts
  events : List Event
  observed : Output
  deriving Repr

def Trial.access (t : Trial) : List Intrinsic.Access :=
  if t.warm then [⟨addressLabel 22,[0]⟩,⟨0x1031,[1]⟩] else []

def Trial.offer (t : Trial) : GasFees.Offer := ⟨t.intrinsic+t.gas,20,4,7,t.amount⟩

def Trial.program (t : Trial) : Program :=
  let p : Program := {
    code := t.code, initial := [(0,9),(1,7)],
    context := {
      coinbase := addressLabel 23, number := 257, firstLog := 1,
      transaction := 1, txIndex := 1, blockHash := 73},
    peers := [(0x1031,{balance := 41, code := t.guest})]}
  publicFrame p t.offer (addressLabel 21) (addressLabel 22) 77 817000 t.access

def Trial.request (t : Trial) (tr : Run) := VMShared.request t.program tr.first.last

-- The code account's storage is only sampled after the replay.
def Trial.passive (t : Trial) : Program := {code := t.guest, initial := [(0,11),(1,13)]}
def Trial.passiveWorld (t : Trial) : World := {warm := prewarmed 0x1031 t.access}

def snapshot (t : Trial) (d : Request) (amount : Nat) (caller : World) : Snapshot :=
  ⟨sample d.p caller (d.p.context.balance+amount),sample t.passive t.passiveWorld d.peer.balance,
    decide (d.b ∈ caller.addresses),caller.counter,caller.logs.length⟩

def first : Revisions := ⟨0,[]⟩

def probe (t : Trial) (amount : Nat) (outer inner : Bool) : Probe :=
  ⟨4000101 - GasFees.prepay t.offer - amount, layout first outer inner⟩

def summary (t : Trial) (tr : Run) : Output :=
  let d := t.request tr
  let u := usage tr.last.halt
  let r := receipt t.offer 17000 tr.last.halt
  let pool := GasFees.returnGas t.offer u (GasFees.buy t.offer 4000101 800000).pool
  let payer := payerAfter t.offer 4000101 d.p tr.last.halt
  let moved := transfer d.p tr.last.halt
  let final := snapshot t d moved (parentWorld d tr)
  let sent := snapshot t d d.p.value d.marked
  let kept := snapshot t d d.p.value (after d tr.middle)
  let report : VMStateful.Observed :=
    ⟨tr.last.halt.why,u.left,u.counter,r.output,r.status,r.gas,r.cumulative,
      GasFees.remaining t.offer u,pool,payer,29 + GasFees.reward t.offer u,
      receiptLogs d.p tr.last.halt,⟨exchange d tr.middle,tr.middle.events⟩,tr.middle.halt.why,tr.middle.protection,
      (resume d tr.middle).bytes,(resume d tr.middle).response,sent,kept,final,Durable.project final⟩
  let q := child d
  let outer := tr.last.halt.why.success
  let inner := tr.middle.halt.why.success
  ⟨report,⟨q.context.address,q.context.sender,q.value,d.b⟩,⟨4000101,first⟩,
    probe t d.p.value true true,probe t d.p.value true inner,probe t moved outer inner⟩

def Trial.admitted (t : Trial) : Bool :=
  let entry := accountEntry t.program t.access 62744 t.offer 4000101 800000
  decide (Intrinsic.payload (Intrinsic.measure [] t.access) ≤ Intrinsic.accountLimit) &&
  decide (t.intrinsic = initialCost t.program t.access 62744) &&
  decide (entry.verdict = .ready) && decide (entry.purchase.left = t.gas) &&
  decide (GasFees.gate t.offer 4000101 800000 = .ok)

def Trial.accepts (t : Trial) : Bool :=
  t.admitted && supported t.program && decide (t.program.code.length + 32 < 2^63) &&
    decide (t.gas < 2^63) && decide (t.events.length+t.observed.report.callback.events.length+97 ≤ t.gas)

def check (t : Trial) :=
  t.accepts && match replay t.program t.gas t.cuts with
    | none => false
    | some tr => decide (parentEvents t.program tr = t.events ∧ summary t tr = t.observed)

structure Agrees (t : Trial) (tr : Run) : Prop where
  admitted : t.admitted
  ran : replay t.program t.gas t.cuts = some tr
  execution : Checked (t.request tr) t.gas tr
  observations : parentEvents t.program tr = t.events ∧ summary t tr = t.observed
  single : SingleCall tr
  settled : Fees (t.request tr) t.offer t.intrinsic 17000 800000 4000101 817000 tr

theorem canonical {t : Trial} (checked : check t) : ∃ tr, Agrees t tr := by
  simp only [check,Trial.accepts,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨entry,profile⟩,wide⟩,small⟩,_⟩,test⟩ := checked
  cases ran : replay t.program t.gas t.cuts with
  | none => simp [ran] at test
  | some tr =>
    simp only [ran,decide_eq_true_eq] at test
    have valid := entry
    simp only [Trial.admitted,Bool.and_eq_true,decide_eq_true_eq] at valid
    have ready := (replayed ⟨wide,(supportExact _).mp profile⟩ small ran).1
    exact ⟨tr,entry,ran,ready,test,single ran,settle ready (GasFees.accepted.mp valid.2) rfl rfl rfl (by decide)⟩

end Ghost.VMShared

#print axioms Ghost.VMShared.canonical
