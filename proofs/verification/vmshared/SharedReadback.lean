import SharedRevisions

namespace Ghost.VMShared

open Ghost.VMFlow
open Ghost.VMStateful (Request Run Frame Other untouched parentWorld)
open Ghost.VMCalls (Work copyRun save nestedScopes)
open Ghost.Rollback (Reference Account Database View project validSave)

variable {d : Request} {tr : Run} {budget : Nat} {base payer : Account} {r : Reference}

theorem finished (checked : Checked d budget tr) (ready : Prepared d base payer budget r) :
    Kept d base payer r (transfer d.p tr.last.halt) (parentWorld d tr)
      (view (copyRun r (transaction d base payer tr))) := by
  have returned := resumed checked ready
  have endWorld := checked.later.mirror returned.caller
  rw [transaction,transfer,parentWorld]
  cases success : tr.last.halt.why.success with
  | false =>
    change Kept d base payer r 0 (start d.p 0).world (view r)
    exact ⟨ready.caller,ready.paid,untouched _ _⟩
  | true =>
    exact returned.edits ready.distinct checked.route checked.later.edits (endWorld success)

-- Log references resolve back to the actual retained payloads. An
-- aborted outer call also discards earlier successful child edits.
structure ReceiptState (d : Request) (tr : Run) (base payer : Account) (r : Reference) (v : View) : Prop where
  retained : Kept d base payer r (transfer d.p tr.last.halt) (parentWorld d tr) v
  storage : ∃ obj, v.objects d.a = some obj ∧
    obj.balance = base.balance + transfer d.p tr.last.halt ∧
    ∀ k, obj.storage k = finalSlot d.p tr.last.halt k
  refund : v.refund = (usage tr.last.halt).counter
  entries : (v.logs d.p.context.transaction).map (resolve d.p tr.last.halt) =
    (receiptLogs d.p tr.last.halt).map some
  size : v.logSize = d.p.context.firstLog + (receiptLogs d.p tr.last.halt).length

theorem receiptState {v : View}
    (held : Kept d base payer r (transfer d.p tr.last.halt) (parentWorld d tr) v) :
    ReceiptState d tr base payer r v := by
  have logs : (parentWorld d tr).logs = retained tr.last.halt := by
    cases success : tr.last.halt.why.success <;> simp [retained,parentWorld,success,start]
  refine ⟨held,⟨_,held.caller.storage,rfl,?_⟩,?_,?_,?_⟩
  · intro key
    cases success : tr.last.halt.why.success <;>
      simp only [contract,finalSlot,parentWorld,success,Bool.false_eq_true,↓reduceIte] <;> rfl
  · rw [held.caller.counter]
    cases success : tr.last.halt.why.success <;> simp [usage,parentWorld,success,start]
  · rw [held.caller.logs,logs,resolveLogs]
  · rw [held.caller.size,logs,(publishedPayloads _ _).2]

structure Readback (d : Request) (tr : Run) (base payer : Account) (r : Reference)
    (sent back last : Database) : Prop where
  enters : VMCalls.execute (project (save r)) (into d base payer tr) = some sent
  returns : VMCalls.execute (project (save r)) (through d base payer tr) = some back
  ends : VMCalls.execute (project r) (transaction d base payer tr) = some last
  entry : Kept d base payer r d.p.value d.marked sent.journal.ledger.view
  result : Kept d base payer r d.p.value (after d tr.middle) back.journal.ledger.view
  final : ReceiptState d tr base payer r last.journal.ledger.view
  ids : let ids := revisions (project r)
        revisions sent = layout ids true true ∧
        revisions back = layout ids true tr.middle.halt.why.success ∧
        revisions last = layout ids tr.last.halt.why.success tr.middle.halt.why.success
  inner : tr.middle.halt.why.success = false → back.journal = sent.journal
  outer : tr.last.halt.why.success = false → last.journal = r.current ∧
    last.validRevisions = (project r).validRevisions

theorem database (checked : Checked d budget tr) (one : SingleCall tr)
    (ready : Prepared d base payer budget r) :
    ∃ sent back last, Readback d tr base payer r sent back last := by
  have start := nestedScopes (save r) (validSave r ready.valid) (into d base payer tr)
  have ret := nestedScopes (save r) (validSave r ready.valid) (through d base payer tr)
  have endTx := nestedScopes r ready.valid (transaction d base payer tr)
  refine ⟨_,_,_,start.run,ret.run,endTx.run,markEntry (beforeCall checked ready),
    resumed checked ready,receiptState (finished checked ready),revisionTrace checked.route one r base payer,?_,?_⟩
  · intro failed
    rw [through,invokeBody checked.route,failed]
    rfl
  · intro failed
    rw [transaction,failed]
    exact ⟨rfl,rfl⟩

end Ghost.VMShared

#print axioms Ghost.VMShared.finished
#print axioms Ghost.VMShared.receiptState
#print axioms Ghost.VMShared.database
