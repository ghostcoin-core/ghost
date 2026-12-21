import ActualCalls

namespace Ghost.Meter

def limit (budget entry : Nat) :=
  min (cap (budget-entry-100)) (budget-entry-100-16)

theorem fitsClose (front : List Bill) (charge initial : Nat) :
    (∃ left, Run initial (close front charge) left) ↔
    need front ≤ initial ∧ expense front + 116 ≤ initial ∧
    charge ≤ limit initial (expense front) := by
  have last := totals.2.2.2.1
  rw [minimum,close,joinNeed,need,last,limit,Nat.le_min,exactCap]
  dsimp only
  omega

theorem unspent {front : List Bill} {charge initial left : Nat}
    (h : Run initial (close front charge) left) :
    expense front + 116 + charge + left = initial := by
  have total := (lowerBound h).2
  rw [close,joinExpense,expense,totals.2.2.1] at total
  dsimp only at total
  omega

theorem cancelRate (charge : Nat) :
    (∃ left, Run allowance (close beforeCancel charge) left) ↔ charge ≤ 242489 := by
  rw [fitsClose,totals.1,totals.2.2.2.2.1]
  simp [allowance,limit,cap]

theorem payRate (charge : Nat) :
    (∃ left, Run allowance (close beforePay charge) left) ↔ charge ≤ 226425 := by
  rw [fitsClose,totals.2.1,totals.2.2.2.2.2]
  simp [allowance,limit,cap]

theorem anyRecommit {charge left : Nat} :
    Run allowance (close beforeCancel charge) left ↔
    charge ≤ 242489 ∧ charge + left = 246322 := by
  have eq : need (close beforeCancel charge) ≤ allowance ↔ charge ≤ 242489 := by
    rw [← minimum,cancelRate]
  rw [exactRun,eq,close,joinExpense,expense,totals.1,totals.2.2.1,allowance]
  dsimp only
  omega

theorem anyRelease {charge left : Nat} :
    Run allowance (close beforePay charge) left ↔
    charge ≤ 226425 ∧ charge + left = 230003 := by
  have eq : need (close beforePay charge) ≤ allowance ↔ charge ≤ 226425 := by
    rw [← minimum,payRate]
  rw [exactRun,eq,close,joinExpense,expense,totals.2.1,totals.2.2.1,allowance]
  dsimp only
  omega

theorem actual : Run allowance (priced cancel) 215322 ∧ Run allowance (priced release) 174003 := by
  rw [splitCosts.1,splitCosts.2,anyRecommit,anyRelease]
  decide

theorem startingGas :
    need (priced cancel) = 35154 ∧ need (priced release) = 76869 := by
  rw [splitCosts.1,splitCosts.2,close,close,joinNeed,joinNeed,need,need,totals.1,totals.2.1,
      totals.2.2.2.2.1,totals.2.2.2.2.2,totals.2.2.2.1]
  decide

def logCharge := 3 * logBase + 5 * topicCost + payload * logByte

theorem components : payload = 532 ∧ logCharge = 7256 ∧
    estimate = recommit + appendCost + logCharge ∧ estimate = 238256 := by decide

theorem candidate : Run allowance (close beforeCancel estimate) 8066 ∧
    estimate + 4233 = 242489 := by
  rw [anyRecommit]
  decide

theorem lastRate : Run allowance (close beforeCancel 242489) 3833 ∧
    ¬∃ left, Run allowance (close beforeCancel 242490) left := by
  rw [anyRecommit,cancelRate]
  decide

theorem priceRange (extra : Nat) :
    (∃ left, Run allowance (close beforeCancel (estimate+extra)) left) ↔ extra ≤ 4233 := by
  rw [cancelRate,estimate]
  omega

end Ghost.Meter

#print axioms Ghost.Meter.fitsClose
#print axioms Ghost.Meter.unspent
#print axioms Ghost.Meter.cancelRate
#print axioms Ghost.Meter.payRate
#print axioms Ghost.Meter.anyRecommit
#print axioms Ghost.Meter.anyRelease
#print axioms Ghost.Meter.actual
#print axioms Ghost.Meter.startingGas
#print axioms Ghost.Meter.components
#print axioms Ghost.Meter.candidate
#print axioms Ghost.Meter.lastRate
#print axioms Ghost.Meter.priceRange
