import StatefulObserved

namespace Ghost.VMStateful

theorem counts : observed.length = 56 ∧
    (observed.map (fun t => t.events.length)).sum = 1793 ∧
    (observed.map (fun t => t.observed.callback.events.length)).sum = 671 ∧
    (observed.filter (fun t => t.observed.status)).length = 47 ∧
    (observed.filter (fun t => t.observed.protection)).length = 8 ∧
    (observed.filter (fun t => t.observed.callback.call.kind == .static)).length = 17 := by decide +kernel

theorem outcomes :
    (observed.filter (fun t => t.observed.callback.call.child.result == .success)).length = 30 ∧
    (observed.filter (fun t => t.observed.callback.call.child.result == .exception)).length = 20 ∧
    (observed.filter (fun t => t.observed.callback.call.child.result == .revert)).length = 6 ∧
    (observed.filter (fun t => t.observed.callback.call.child.result == .success &&
      !t.observed.status)).length = 5 := by decide +kernel

theorem calls : ordinaryCalls.all check := by decide +kernel
theorem combined : dirtySlots.all check := by decide +kernel
theorem childErrors : childFailures.all check := by decide +kernel
theorem parentErrors : parentFailures.all check := by decide +kernel
theorem reads : staticReads.all check := by decide +kernel
theorem protection : staticWrites.all check := by decide +kernel

theorem branchCases : controlFlow.all check := by decide +kernel

theorem compiled : observed.all check := by
  simp only [observed,List.all_append,calls,combined,childErrors,parentErrors,reads,protection,branchCases]
  rfl

theorem correspondence {t : Trial} (present : t ∈ observed) :
    ∃ tr, Agrees t tr := canonical (List.all_eq_true.mp compiled _ present)

theorem unique {t : Trial} (present : t ∈ observed) {tr : Run} {cuts : Cuts}
    (ran : replay t.program t.target t.gas cuts = some tr) :
    t.cuts = cuts ∧ Agrees t tr := by
  obtain ⟨known,checked⟩ := correspondence present
  obtain ⟨same,rfl⟩ := replayUnique checked.ran ran
  exact ⟨same,checked⟩

theorem conserved {t : Trial} (present : t ∈ observed) :
    t.observed.final.parent.balance + t.observed.final.child.balance = 118 := by
  obtain ⟨tr,checked⟩ := correspondence present
  have funds := checked.settled.internal
  have observedCall : (t.request tr).b = 0x1031 := by
    have fixed : (t.request tr).p.peers = [(0x1031,{balance:=41,code:=t.guest})] := rfl
    have seen := checked.execution.route.existsPeer
    rw [fixed] at seen
    by_cases same : (t.request tr).b = 0x1031
    · exact same
    have no : ((t.request tr).b == 0x1031) = false := by simpa using same
    simp [List.lookup,no] at seen
  have target : (t.request tr).peer.balance = 41 := by
    rw [Request.peer,observedCall]
    rfl
  rw [target] at funds
  rw [← checked.observations.2]
  exact funds

end Ghost.VMStateful

#print axioms Ghost.VMStateful.counts
#print axioms Ghost.VMStateful.outcomes
#print axioms Ghost.VMStateful.calls
#print axioms Ghost.VMStateful.combined
#print axioms Ghost.VMStateful.childErrors
#print axioms Ghost.VMStateful.parentErrors
#print axioms Ghost.VMStateful.reads
#print axioms Ghost.VMStateful.protection
#print axioms Ghost.VMStateful.branchCases
#print axioms Ghost.VMStateful.compiled
#print axioms Ghost.VMStateful.correspondence
#print axioms Ghost.VMStateful.unique
#print axioms Ghost.VMStateful.conserved
