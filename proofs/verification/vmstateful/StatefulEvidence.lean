import StatefulChecks
import StatefulInspect

namespace Ghost.VMStateful

open Ghost.VMFlow
open Ghost.Rollback (Reference Database Account project)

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

theorem protectedWrite (present : t ∈ observed) (blocked : t.observed.protection) :
    t.observed.callback.call.kind = .static ∧ t.observed.callback.call.child.result = .exception ∧
    t.observed.callback.call.child.left = 0 ∧
    ∃ e, t.observed.callback.events.getLast? = some e ∧ writes.contains e.opcode := by
  obtain ⟨tr,ok⟩ := correspondence present
  rw [← ok.observations.2] at blocked ⊢
  obtain ⟨static,tag,left,writer⟩ := ok.execution.child.protection blocked
  have mode := of_decide_eq_true static
  refine ⟨mode,?_,left,writer⟩
  change (childResult tr.middle.halt).result = _
  rw [childResult,tag]
  rfl

theorem failedPair (present : t ∈ observed) (failed : t.observed.status = false) :
    t.observed.final.parent = sample t.program (start t.program 0).world t.program.context.balance ∧
    t.observed.counter = 0 ∧ t.observed.entries = [] := by
  obtain ⟨tr,ok⟩ := correspondence present
  rw [← ok.observations.2] at failed ⊢
  change tr.last.halt.why.success = false at failed
  obtain ⟨before,_,amount,_,refund,none⟩ := rollbackBoth (t.request tr) tr failed
  refine ⟨?_,refund,none⟩
  change sample _ (parentWorld (t.request tr) tr) (callerBalance (t.request tr) tr) = _
  rw [before,amount]
  rfl

end Ghost.VMStateful

#print axioms Ghost.VMStateful.database
#print axioms Ghost.VMStateful.protectedWrite
#print axioms Ghost.VMStateful.failedPair
