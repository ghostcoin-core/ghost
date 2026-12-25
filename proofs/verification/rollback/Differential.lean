import Observed

namespace Ghost.Rollback

theorem stateDBRows : observed.length = 15 ∧ replay {} observed = true := by
  decide +kernel

theorem fundingRows :
    observedCommits.length = 6 ∧ runFunding {} fundingBatches = some observedCommits := by
  decide +kernel

theorem fundingConservation :
    ∀ row ∈ observedCommits, row.sender + row.totalIn = original ∧ row.totalOut = 0 := by
  decide +kernel

end Ghost.Rollback

#print axioms Ghost.Rollback.stateDBRows
#print axioms Ghost.Rollback.fundingRows
#print axioms Ghost.Rollback.fundingConservation
