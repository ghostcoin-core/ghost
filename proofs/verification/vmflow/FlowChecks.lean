import FlowObserved

namespace Ghost.VMFlow

theorem fixtures : observed.length = 48 ∧ (observed.map (fun t => t.events.length)).sum = 262 ∧
    (observed.map Trial.name).Nodup := by decide

set_option maxHeartbeats 2500000 in
theorem compiled : observed.all check := by decide +kernel

theorem realFrames {t : Trial} (recorded : t ∈ observed) :
    ∃ tr qs, run t.program (t.gas+1) (start t.program t.gas) = some tr ∧
      Result t.program t.gas (start t.program t.gas) tr ∧
      tr.events = t.events ∧ summary t.program t.offer tr.halt = t.observed ∧
      Settled t.program t.offer t.gas t.intrinsic 17000 800000 4000101 817000 tr qs :=
  canonical (List.all_eq_true.mp compiled _ recorded)

end Ghost.VMFlow

#print axioms Ghost.VMFlow.fixtures
#print axioms Ghost.VMFlow.compiled
#print axioms Ghost.VMFlow.realFrames
