import SharedObserved

namespace Ghost.VMShared

open Ghost.VMStateful (Run Cuts)

theorem counts : observed.length = 40 ∧
    (observed.map (fun t => t.events.length)).sum = 1468 ∧
    (observed.map (fun t => t.observed.report.callback.events.length)).sum = 766 ∧
    (observed.filter (fun t => t.observed.report.status)).length = 30 ∧
    (observed.filter (fun t => t.observed.report.callback.call.kind == .callCode)).length = 20 ∧
    (observed.filter (fun t => t.observed.report.callback.call.kind == .delegate)).length = 20 := by decide +kernel

theorem outcomes :
    (observed.filter (fun t => t.observed.report.callback.call.child.result == .success)).length = 28 ∧
    (observed.filter (fun t => t.observed.report.callback.call.child.result == .exception)).length = 6 ∧
    (observed.filter (fun t => t.observed.report.callback.call.child.result == .revert)).length = 6 ∧
    (observed.filter (fun t => t.observed.report.callback.call.child.result == .success &&
      !t.observed.report.status)).length = 6 := by decide +kernel

theorem contexts : identityCalls.all check := by decide +kernel
theorem changes : rewriteCalls.all check := by decide +kernel
theorem errors : failedChildren.all check := by decide +kernel
theorem outerErrors : failedParents.all check := by decide +kernel
theorem branches : branchCalls.all check := by decide +kernel

theorem compiled : observed.all check := by
  simp only [observed,List.all_append,contexts,changes,errors,outerErrors,branches]
  rfl

theorem correspondence {t : Trial} (present : t ∈ observed) :
    ∃ tr, Agrees t tr := canonical (List.all_eq_true.mp compiled _ present)

theorem unique {t : Trial} (present : t ∈ observed) {tr : Run} {cuts : Cuts}
    (ran : replay t.program t.gas cuts = some tr) :
    t.cuts = cuts ∧ Agrees t tr := by
  obtain ⟨known,checked⟩ := correspondence present
  obtain ⟨same,rfl⟩ := replayUnique checked.ran ran
  exact ⟨same,checked⟩

end Ghost.VMShared

#print axioms Ghost.VMShared.counts
#print axioms Ghost.VMShared.outcomes
#print axioms Ghost.VMShared.contexts
#print axioms Ghost.VMShared.changes
#print axioms Ghost.VMShared.errors
#print axioms Ghost.VMShared.outerErrors
#print axioms Ghost.VMShared.branches
#print axioms Ghost.VMShared.compiled
#print axioms Ghost.VMShared.correspondence
#print axioms Ghost.VMShared.unique
