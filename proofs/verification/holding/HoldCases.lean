import HoldEvidence
import HoldObserved

namespace Ghost.HoldCheck

set_option maxHeartbeats 8000000 in
theorem compared : observed.length = 396 ∧ observed.all agrees = true := by
  decide +kernel

def events : List Event := [.request 5 10,.reply true false 5 6,.reply true true 6 8,
  .request 10 10,.reply true true 12 13,.cleanup 15]

theorem single : (run none events).accepted = 1 ∧ (run none events).issued = 1 ∧
    (run none events).after = none := by decide

theorem expiredDuring : (verify true true 19 20 (some ⟨20,false⟩)).1 = .expired := by decide

theorem cap : deadline (maxTime - 1) 3 = maxTime ∧
    check maxTime (some ⟨deadline (maxTime - 1) 3,false⟩) = .expired := by decide

theorem tied : clean 12 14 [(12,1),(12,3),(13,2),(14,4)] = [(13,2),(14,4)] := by decide

-- The book has forgotten expired values. Fresh randomness and an
-- authoritative book are external requirements.
theorem separateIssues :
    (run none (events ++ [.request 16 10,.reply true true 17 18])).accepted = 2 := by decide

end Ghost.HoldCheck

#print axioms Ghost.HoldCheck.compared
#print axioms Ghost.HoldCheck.single
#print axioms Ghost.HoldCheck.expiredDuring
#print axioms Ghost.HoldCheck.cap
#print axioms Ghost.HoldCheck.tied
#print axioms Ghost.HoldCheck.separateIssues
