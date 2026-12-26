import ReorgRows

namespace Ghost.Reorganization

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem compiled : recorded.length = 16 ∧ recorded.all agrees = true := by decide

theorem observed {r : Row} (h : r ∈ recorded) :
    execute r = (r.failure, r.afterReorg, r.afterHead) := by
  exact eq_of_beq (List.all_eq_true.mp compiled.2 r h)

end Ghost.Reorganization

#print axioms Ghost.Reorganization.compiled
#print axioms Ghost.Reorganization.observed
