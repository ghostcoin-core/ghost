import PaymentList

namespace Ghost.Amounts

def triple : Parts := ⟨2^80-1,2^80-1,2^80-1⟩
def largest : Parts := ⟨2^95-1,2^95-1,1⟩

theorem doubleCarry :
    into triple 0 = 0 ∧ into triple 1 = 2 ∧ into triple 2 = 2 ∧
    into triple 3 = 2 ∧ into triple 4 = 2 ∧ into triple 5 = 2 ∧ into triple 6 = 0 := by
  decide

theorem wide : Satisfies (pub triple) (grid triple) ∧
    Records (pub triple) (grid triple) (3 * (2^80-1)) triple :=
  ⟨constructed _ (by decide),reports (by decide : triple.sum < 2^96)⟩

theorem top : Possible (2^96-1) largest := (exactRange ..).mpr (by decide)

theorem tooMuch : ¬Possible (2^96) {largest with fee := 2} :=
  noExtraLimb _ (by decide) _

theorem completeWithdrawal : Schedule 1000 [(100,5),(880,15)] 0 :=
  (exactSchedule ..).mpr (by unfold payouts charges; decide)

theorem noThirdPayment {left} : ¬Schedule 1000 [(100,5),(880,15),(1,0)] left :=
  exactExhaustion (ys := [(1,0)]) completeWithdrawal (by unfold payouts charges; decide)

theorem feeOnlyCase : Possible 50 ⟨0,0,50⟩ := (exactRange ..).mpr (by decide)

end Ghost.Amounts

#print axioms Ghost.Amounts.doubleCarry
#print axioms Ghost.Amounts.wide
#print axioms Ghost.Amounts.top
#print axioms Ghost.Amounts.tooMuch
#print axioms Ghost.Amounts.completeWithdrawal
#print axioms Ghost.Amounts.noThirdPayment
#print axioms Ghost.Amounts.feeOnlyCase
