import StatefulLogs

namespace Ghost.VMStateful

open Ghost.VMFlow
open Ghost.Rollback (Reference Account View project Database)

def parentWorld (d : Request) (tr : Run) :=
  if tr.last.halt.why.success then tr.last.halt.world else (start d.p 0).world

def childWorld (d : Request) (tr : Run) :=
  if tr.last.halt.why.success then keptWorld d tr.middle else initialSlots d

structure AccountState (v : View) (address balance : Nat) (p : Program) (w : World) : Prop where
  account : ∃ obj, v.objects address = some obj ∧ obj.balance = balance ∧ obj.storage = readSlot p w.slots
  access : ∀ k, v.slots (address,k) = decide (k ∈ w.warm)
  transient : ∀ k, v.transient (address,k) = lookup k w.transient

structure ReceiptState (d : Request) (tr : Run) (v : View) : Prop where
  parent : AccountState v d.a (callerBalance d tr) d.p (parentWorld d tr)
  child : AccountState v d.b (calleeBalance d tr) d.child (childWorld d tr)
  refund : v.refund = (usage tr.last.halt).counter
  addresses : ∀ b, v.warm b = decide (b ∈ (parentWorld d tr).addresses)
  entries : (v.logs d.p.context.transaction).map (resolve d tr) = (logs d tr).map some
  size : v.logSize = d.p.context.firstLog + (logs d tr).length

variable {d : Request} {budget : Nat} {tr : Run} {base guest : Account} {db : Database} {r : Reference}

theorem readback (paid : base.balance = d.p.context.balance) (had : guest.balance = d.peer.balance)
    (held : Readback d base guest budget r tr.middle tr.last db) :
    ReceiptState d tr db.journal.ledger.view := by
  have parent : Mirror d.p d.a (paidBase base (moved d tr)) (parentWorld d tr)
    db.journal.ledger.view := held.parent
  have child : Local d.child d.b (received guest (moved d tr)) (childWorld d tr)
    db.journal.ledger.view := held.child
  have emitted : (parentWorld d tr).logs = retained tr.last.halt := by
    cases success : tr.last.halt.why.success <;> simp [retained,parentWorld,success,start]
  refine ⟨⟨⟨_,parent.storage,?_,rfl⟩,parent.warm,parent.transit⟩,
    ⟨⟨_,child.storage,?_,rfl⟩,child.warm,child.transit⟩,?_,parent.addresses,?_,?_⟩
  · simp only [contract,paidBase,callerBalance,paid]
  · simp only [contract,received,calleeBalance,had]
  · rw [parent.counter]
    cases success : tr.last.halt.why.success <;> simp [usage,parentWorld,success,start]
  · rw [parent.logs,emitted,logReferences]
  · rw [parent.size,emitted,(logPayloads _ _).2]

theorem receiptJournal (checked : Checked d budget tr) (valid : Rollback.Valid r)
    (parent : Mirror d.p d.a base (start d.p budget).world (view r))
    (sibling : Local d.child d.b guest (initialSlots d) (view r))
    (paid : base.balance = d.p.context.balance) (had : guest.balance = d.peer.balance) :
    ∃ db, VMCalls.execute (project r) (transaction d base guest tr.first tr.middle tr.last) = some db ∧
      ReceiptState d tr db.journal.ledger.view ∧
      (tr.last.halt.why.success = false → db.journal = r.current ∧
        db.validRevisions = (project r).validRevisions ∧ r.next < db.nextRevisionId) := by
  obtain ⟨db,action,held⟩ := dualReadback valid parent sibling checked.early checked.cut
    checked.route checked.child checked.later
  exact ⟨db,action,readback paid had held,held.reverted⟩

theorem rollbackChild (d : Request) (tr : Run) (failed : tr.middle.halt.why.success = false) :
    childWorld d tr = initialSlots d ∧ keptValue d tr.middle = 0 ∧
    after d tr.middle = d.marked ∧ (outcome d tr.middle).flag = 0 := by
  simp [childWorld,keptWorld,keptValue,after,failed,(parentResult _ _).1]

theorem rollbackBoth (d : Request) (tr : Run) (failed : tr.last.halt.why.success = false) :
    parentWorld d tr = (start d.p 0).world ∧ childWorld d tr = initialSlots d ∧
    callerBalance d tr = d.p.context.balance ∧ calleeBalance d tr = d.peer.balance ∧
    (usage tr.last.halt).counter = 0 ∧ logs d tr = [] := by
  simp [parentWorld,childWorld,callerBalance,calleeBalance,moved,usage,logs,retained,failed]

end Ghost.VMStateful

#print axioms Ghost.VMStateful.readback
#print axioms Ghost.VMStateful.receiptJournal
#print axioms Ghost.VMStateful.rollbackChild
#print axioms Ghost.VMStateful.rollbackBoth
