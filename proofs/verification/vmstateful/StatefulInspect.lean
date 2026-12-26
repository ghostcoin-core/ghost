import StatefulTrials

namespace Ghost.VMStateful

open Ghost.VMFlow
open Ghost.Rollback (Reference Database Account View project validSave)
open Ghost.VMCalls (Work copyRun save nestedScopes)

def sampleFrom (v : View) (address : Nat) : Sample :=
  let obj := (v.objects address).getD {}
  ⟨obj.balance,keys.map obj.storage,keys.map (fun k => v.slots (address,k)),
    keys.map (fun k => v.transient (address,k))⟩

def inspect (d : Request) (v : View) : Snapshot :=
  ⟨sampleFrom v d.a,sampleFrom v d.b,v.warm d.b,v.refund,v.logSize-d.p.context.firstLog⟩

section

variable {p : Program} {v : View} {a : Nat} {base guest : Account} {caller callee : World}
  {d : Request} {r : Reference} {tr : Run} {budget : Nat}

theorem sampleWords (held : Local p a base caller v) :
    sampleFrom v a = sample p caller base.balance := by
  simp only [sampleFrom,held.storage,Option.getD_some,contract,sample,held.warm,held.transit]

theorem sampleState (amount : Nat) (paid : base.balance = d.p.context.balance) (had : guest.balance = d.peer.balance)
    (parent : Local d.p d.a (paidBase base amount) caller v)
    (sibling : Local d.child d.b (received guest amount) callee v)
    (seen : v.warm d.b = decide (d.b ∈ caller.addresses))
    (refund : v.refund = caller.counter)
    (size : v.logSize = d.p.context.firstLog+caller.logs.length) :
    inspect d v = snapshot d amount caller callee := by
  rw [inspect,sampleWords parent,sampleWords sibling,seen,refund,size,Nat.add_sub_cancel_left]
  simp only [snapshot,paidBase,received,paid,had]

def through (d : Request) (base guest : Account) (tr : Run) : Work :=
  .pair tr.first.body (nested d base guest tr.middle)

def into (d : Request) (base guest : Account) (tr : Run) : Work :=
  .pair tr.first.body (.pair (.edit (.address d.b)) (.scope false (deliver d base guest)))

structure Samples (d : Request) (base guest : Account) (r : Reference) (tr : Run)
    (sent returned final : Database) : Prop where
  entry : VMCalls.execute (project (save r)) (into d base guest tr) = some sent
  exit : VMCalls.execute (project (save r)) (through d base guest tr) = some returned
  endTx : VMCalls.execute (project r) (transaction d base guest tr.first tr.middle tr.last) = some final
  start : inspect d sent.journal.ledger.view = snapshot d d.value d.marked (initialSlots d)
  middle : inspect d returned.journal.ledger.view =
    snapshot d (keptValue d tr.middle) (after d tr.middle) (keptWorld d tr.middle)
  finish : inspect d final.journal.ledger.view = finalState d tr
  receipt : ReceiptState d tr final.journal.ledger.view

theorem inspectLedger (checked : Checked d budget tr) (valid : Rollback.Valid r)
    (parent : Mirror d.p d.a base (start d.p budget).world (view r))
    (sibling : Local d.child d.b guest (initialSlots d) (view r))
    (paid : base.balance = d.p.context.balance) (had : guest.balance = d.peer.balance) :
    ∃ sent returned final, Samples d base guest r tr sent returned final := by
  have head := checked.early.mirror (r := save r) parent
  rw [checked.cut] at head
  have untouched := sibling.preserve (otherWork (save r) checked.route.distinct checked.early.edits)
  obtain ⟨sender,recipient⟩ := transfer checked.route.distinct head untouched
  obtain ⟨after,resident⟩ := resumeLedger checked.route checked.child head untouched
  obtain ⟨db,done,held⟩ := dualReadback valid parent sibling checked.early checked.cut
    checked.route checked.child checked.later
  have entered : Local d.child d.b (received guest d.value) (initialSlots d)
      (view (enterLedger d base guest (copyRun (save r) tr.first.body))) := by
    refine ⟨?_,recipient.warm,recipient.transit⟩
    rw [recipient.storage]
    simp only [contract,Request.initial,readParked,initialSlots]
  have sent := nestedScopes (save r) (validSave r valid) (into d base guest tr)
  have back := nestedScopes (save r) (validSave r valid) (through d base guest tr)
  refine ⟨_,_,db,sent.run,back.run,done,?_,?_,?_,readback paid had held⟩
  · exact sampleState d.value paid had sender entered (recipient.addresses _) recipient.counter recipient.size
  · exact sampleState _ paid had (isolate after) resident (after.addresses _) after.counter after.size
  · exact sampleState _ paid had (isolate held.parent) held.child
      (held.parent.addresses _) held.parent.counter held.parent.size

end

variable {t : Trial} {tr : Run} {base guest : Account} {r : Reference}

-- Use the exact observations, including the transaction-relative log
-- count, to inspect all three journal checkpoints independently.
theorem database (agrees : Agrees t tr) (valid : Rollback.Valid r)
    (parent : Mirror (t.request tr).p (t.request tr).a base (start (t.request tr).p t.gas).world (view r))
    (sibling : Local (t.request tr).child (t.request tr).b guest (initialSlots (t.request tr)) (view r))
    (paid : base.balance = (t.request tr).p.context.balance) (had : guest.balance = (t.request tr).peer.balance) :
    let d := t.request tr
    ∃ sent returned final,
      Samples d base guest r tr sent returned final ∧
      inspect d sent.journal.ledger.view = t.observed.entered ∧
      inspect d returned.journal.ledger.view = t.observed.exited ∧
      inspect d final.journal.ledger.view = t.observed.final ∧
      Durable.project (inspect d final.journal.ledger.view) = t.observed.durable ∧
      (final.journal.ledger.view.logs d.p.context.transaction).map (resolve d tr) =
        t.observed.entries.map some := by
  obtain ⟨sent,returned,final,stages⟩ := inspectLedger agrees.execution valid parent sibling paid had
  have observed := agrees.observations.2
  exact ⟨sent,returned,final,stages,
    stages.start.trans (congrArg Observed.entered observed),
    stages.middle.trans (congrArg Observed.exited observed),
    stages.finish.trans (congrArg Observed.final observed),
    (congrArg Durable.project stages.finish).trans (congrArg Observed.durable observed),
    stages.receipt.entries.trans (congrArg (fun x => x.entries.map some) observed)⟩

end Ghost.VMStateful

#print axioms Ghost.VMStateful.sampleWords
#print axioms Ghost.VMStateful.sampleState
#print axioms Ghost.VMStateful.inspectLedger
#print axioms Ghost.VMStateful.database
