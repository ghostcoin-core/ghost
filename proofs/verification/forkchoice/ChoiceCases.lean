import ChoiceRows

namespace Ghost.Choice

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
theorem compiledRows : recorded.length = 60 ∧ recorded.all agrees = true := by decide

theorem rowIff (r : Row) (h : r ∈ recorded) : outputs r = r.trace := by
  have hall := List.all_eq_true.mp compiledRows.2 r h
  exact of_decide_eq_true (by simpa [agrees] using hall)

end Ghost.Choice

#print axioms Ghost.Choice.compiledRows
#print axioms Ghost.Choice.rowIff
