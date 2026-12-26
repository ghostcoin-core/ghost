import HeadRows

namespace Ghost.HeadPublication

theorem observedPhases :
    observations.length = 16 ∧ observations.all checkPhases = true := by
  decide +kernel

theorem observedTransactions : observations.all checkTxs = true := by
  decide +kernel

theorem observedIndex : observations.all checkIndex = true := by
  decide +kernel

#print axioms observedPhases
#print axioms observedTransactions
#print axioms observedIndex

end Ghost.HeadPublication
