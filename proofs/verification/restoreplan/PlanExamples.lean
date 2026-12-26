import ObservedPlan

namespace Ghost.RestorePlan

theorem publicPlan : actualPlan = plan := by decide
theorem checkedCounts : exhaustive = (1026,21) := by decide

set_option maxHeartbeats 3000000 in
theorem sessionReplay : samples.length = 32 ∧ samples.all sessionMatches = true := by decide

set_option maxHeartbeats 3000000 in
theorem walkReplay : walks.length = 12 ∧ walks.all walkMatches = true := by decide

#print axioms publicPlan
#print axioms checkedCounts
#print axioms sessionReplay
#print axioms walkReplay

end Ghost.RestorePlan
