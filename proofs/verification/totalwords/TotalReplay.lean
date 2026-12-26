import TotalObserved

namespace Ghost.TotalWords

theorem rowCount : recorded.length = 52 := by decide

theorem checkedSamples : recorded.all agrees = true := by decide +kernel

theorem sameSample (r : Sample) (inside : r ∈ recorded) (s : Store)
    (start : observe s = r.before) :
    perform s r.op = (r.accepted, r.after) :=
  compared r s start (List.all_eq_true.mp checkedSamples r inside)

theorem acceptAndReject :
    (recorded.any (fun r => !r.accepted)) = true ∧
    (recorded.any (fun r => r.accepted)) = true := by decide

theorem failingLock :
    ledger ⟨limit-1,0,limit-1⟩ (opening 5) = none := by
  simp [ledger, opening, ideal, valueWords, limit]

theorem failingRecommit (s : Escrow.Slot) :
    ledger ⟨limit-1,5,5⟩ (request s (.recommit 1)) = none := by
  simp [ledger, request, ideal, Escrow.Request.amount, valueWords, limit]

#print axioms rowCount
#print axioms checkedSamples
#print axioms sameSample
#print axioms acceptAndReject
#print axioms failingLock
#print axioms failingRecommit

end Ghost.TotalWords
