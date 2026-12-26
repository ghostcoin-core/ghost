import StatefulChecks
import StatefulInspect

namespace Ghost.VMStateful

open Ghost.VMFlow

variable {t : Trial}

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

#print axioms Ghost.VMStateful.protectedWrite
#print axioms Ghost.VMStateful.failedPair
