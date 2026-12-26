import ReceiptImportRows

namespace Ghost.ReceiptImport

theorem observedCount : observations.length = 56 := by decide +kernel

theorem observedResults : observations.all checkReturn = true := by decide +kernel

theorem observedState : observations.all checkStore = true := by decide +kernel

theorem observedGroups : observations.all checkReadback = true := by decide +kernel

theorem observedCalls : observations.all checkTrace = true := by decide +kernel

#print axioms observedCount
#print axioms observedResults
#print axioms observedState
#print axioms observedGroups
#print axioms observedCalls

end Ghost.ReceiptImport
