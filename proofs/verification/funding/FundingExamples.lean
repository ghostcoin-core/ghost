import ObservedFunding

namespace Ghost.Funding

theorem amountReplay :
    amountCases.length = 7 ∧ amountCases.all (fun (n,r) => decide (amountOf n = r)) = true := by decide

set_option maxHeartbeats 2500000 in
theorem offerReplay : offers.length = 48 ∧ offers.all checkOffer = true := by decide

set_option maxHeartbeats 2500000 in
theorem responseReplay : responses.length = 28 ∧ responses.all checkResponse = true := by decide

theorem fileReplay : fileCases.length = 21 ∧ fileCases.all checkFile = true := by decide

theorem readerReplay : readerCases.length = 12 ∧ readerCases.all checkReader = true := by decide

#print axioms amountReplay
#print axioms offerReplay
#print axioms responseReplay
#print axioms fileReplay
#print axioms readerReplay

end Ghost.Funding
