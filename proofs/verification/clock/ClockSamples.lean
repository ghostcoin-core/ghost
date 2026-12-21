import ClockRows

namespace Ghost.Clock

set_option exponentiation.threshold 512 in
theorem observedRows : examples.length = 92 ∧ examples.all Case.passes = true := by
  decide +kernel

theorem observedTimes : times.length = 14 ∧ times.all TimeCase.passes = true := by
  decide +kernel

theorem measured {x : Case} (row : x ∈ examples) :
    x.d = required x.profile x.g x.h x.t := by
  exact passedValue (List.all_eq_true.mp observedRows.2 x row)

theorem measuredTime {x : TimeCase} (row : x ∈ times) :
    nodeTime x.parent x.t x.now = x.observed := by
  exact of_decide_eq_true (List.all_eq_true.mp observedTimes.2 x row)

end Ghost.Clock

#print axioms Ghost.Clock.observedRows
#print axioms Ghost.Clock.observedTimes
#print axioms Ghost.Clock.measured
#print axioms Ghost.Clock.measuredTime
