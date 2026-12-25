import Observed

namespace Ghost.History

theorem syncReports :
    observed.length = 23 ∧ ∀ row ∈ observed, row.1.tip < window ∧ predict row.1 = row.2 := by decide

theorem walkReports :
    walks.length = 11 ∧ ∀ row ∈ walks, row.count = row.span + 1 ∧
      row.last = row.first + row.span ∧ row.last = 2^64 - 1 := by decide

theorem observedOrder (x : Branch) (row : WalkReport) (tested : row ∈ walks) :
    (visit x row.first row.span).map Block.number = List.range' row.first row.count ∧
    ((visit x row.first row.span).map Block.number).Nodup := by
  obtain ⟨size, last, top⟩ := walkReports.2 row tested
  rw [size]
  exact (walkAppends _ _ _ (by omega)).2

end Ghost.History

#print axioms Ghost.History.syncReports
#print axioms Ghost.History.walkReports
#print axioms Ghost.History.observedOrder
