import SiblingObserved

namespace Ghost.VMSiblings

def calls := observed.flatMap (fun t => t.observed.calls)

theorem counts : observed.length = 8 ∧ calls.length = 30 ∧
    (observed.map (fun t => t.observed.events.length)).sum = 594 ∧
    (calls.map (fun x => x.interaction.events.length)).sum = 985 ∧
    (calls.filter (fun x => x.interaction.call.kind == .call)).length = 22 ∧
    (calls.filter (fun x => x.interaction.call.kind == .static)).length = 8 ∧
    (calls.filter (fun x => x.why.success)).length = 22 ∧
    (calls.filter (fun x => x.why == .reverted)).length = 4 ∧
    (calls.filter (fun x => x.why.exceptional)).length = 4 ∧
    (observed.filter (fun t => !t.observed.status)).length = 2 := by decide +kernel

theorem retained : outcomes.all check := by decide +kernel
theorem reused : refunds.all check := by decide +kernel
theorem repeated : protection.all check := by decide +kernel
theorem exceptional : failures.all check := by decide +kernel

theorem compiled : observed.all check := by
  simp only [observed,List.all_append,retained,reused,repeated,exceptional]
  rfl

end Ghost.VMSiblings

#print axioms Ghost.VMSiblings.counts
#print axioms Ghost.VMSiblings.retained
#print axioms Ghost.VMSiblings.reused
#print axioms Ghost.VMSiblings.repeated
#print axioms Ghost.VMSiblings.exceptional
#print axioms Ghost.VMSiblings.compiled
