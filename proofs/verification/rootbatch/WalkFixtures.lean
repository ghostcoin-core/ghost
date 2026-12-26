import WalkRows
import WalkParents

namespace Ghost.RootBatch

-- The overlay represents a visited header by its observed digest.
-- Distinct pointer identities and equal contents are tested separately.
def verdict (reuse : Bool) (r : WalkRow) := consult r.reply id reuse r.visits

set_option maxHeartbeats 2000000 in
theorem recordedWalk :
    walkRows.all (fun row => decide (verdict true row = row.expected)) = true := by
  decide +kernel

theorem oldWalk {r : WalkRow} (row : r ∈ walkRows) :
    verdict false r = r.expected := by
  rw [verdict,← sameAnswer]
  have h := List.all_eq_true.mp recordedWalk r row
  exact of_decide_eq_true h

theorem walksRecorded : walkRows.length = 40 ∧
    (walkRows.filter fun r => decide (r.expected = .fault)).length = 8 ∧
    (walkRows.filter fun r => decide (r.expected = .unavailable)).length = 24 ∧
    (walkRows.filter fun r => decide (r.expected = .absent)).length = 5 ∧
    (walkRows.filter fun r => decide (r.expected = .accept)).length = 3 := by decide

theorem sharedParent :
    comparisons id true [(1,2),(4,4)] = 2 ∧ comparisons id false [(1,2),(4,4)] = 4 := by decide

theorem distinctCopies :
    comparisons (fun _ => 4) true [(2,3)] = 2 ∧
    touchedParents (fun _ => 4) true [(2,3)] = [] := by decide

#print axioms recordedWalk
#print axioms oldWalk
#print axioms walksRecorded
#print axioms sharedParent
#print axioms distinctCopies

end Ghost.RootBatch
