import IterationRows

namespace Ghost.Iteration

theorem observedIterator :
    observed.length = 6 ∧
    observed.map replay = observed.map (fun r => some r.probes) := by decide

theorem observedForwarding :
    forwardingRows.length = 6 ∧
    forwardingRows.map replaySchedule =
      forwardingRows.map (fun r => (r.delivered, r.tasks)) := by decide

end Ghost.Iteration

#print axioms Ghost.Iteration.observedIterator
#print axioms Ghost.Iteration.observedForwarding
