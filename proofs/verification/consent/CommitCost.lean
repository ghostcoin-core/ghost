import Std
import Caps

namespace Ghost.Approval

structure Offer where
  amount : Nat
  nonce : Nat
  estimate : Nat
  base : Nat
  requestedTip : Nat
  balance : Nat
  deriving DecidableEq

def tip (o : Offer) := min o.requestedTip priorityCap
def price (o : Offer) := 2 * o.base + tip o
def gas (o : Offer) := o.estimate + extraGas
def ceiling (o : Offer) := gas o * price o

def Allowed (o : Offer) :=
  0 < o.amount ∧ o.amount ≤ maxAmount ∧ o.nonce < 2^64 - 1 ∧
  gas o ≤ gasCap ∧ ceiling o ≤ feeCap ∧ o.amount + ceiling o ≤ o.balance

instance (o : Offer) : Decidable (Allowed o) := by unfold Allowed; infer_instance

variable {o : Offer}

theorem limits : gasCap = 500000 ∧ feeCap = 10^16 ∧ priorityCap = 2*10^9 ∧
    extraGas = 63256 ∧ maxAmount+1 = 2^96 ∧ envelopeCap = 16384 ∧ dataLength = 446 := by
  decide

theorem tipBound (o : Offer) :
    tip o ≤ priorityCap ∧ tip o ≤ o.requestedTip ∧ tip o ≤ price o := by
  unfold price tip
  omega

theorem gasRange (ok : Allowed o) :
    63256 ≤ gas o ∧ gas o ≤ 500000 ∧ o.estimate ≤ 436744 := by
  have h := ok.2.2.2.1
  unfold gas gasCap extraGas at *
  omega

theorem priced (o : Offer) : price o ≤ ceiling o := by
  have minimum : 1 ≤ gas o := by unfold gas extraGas; omega
  simpa [ceiling] using Nat.mul_le_mul_right (price o) minimum

theorem machineBounds (ok : Allowed o) :
    o.nonce+1 < 2^64 ∧ gas o < 2^64 ∧ tip o < 2^128 ∧
    price o < 2^128 ∧ o.amount < 2^96 ∧ o.amount + ceiling o < 2^128 := by
  obtain ⟨_,cap,room,gasOk,fees,_⟩ := ok
  have t := tipBound o
  have s := priced o
  have x := limits
  omega

theorem totalAtMost (ok : Allowed o) {used unit : Nat}
    (actualGas : used ≤ gas o) (actualPrice : unit ≤ price o) :
    used * unit ≤ feeCap ∧ o.amount + used*unit ≤ o.balance ∧
      o.amount + used*unit ≤ o.amount + feeCap := by
  have le : used*unit ≤ ceiling o := Nat.mul_le_mul actualGas actualPrice
  have cap := ok.2.2.2.2.1
  have bal := ok.2.2.2.2.2
  omega

theorem afterDebit (ok : Allowed o) {used unit : Nat}
    (u : used ≤ gas o) (p : unit ≤ price o) :
    (o.balance - (o.amount + used * unit)) + o.amount + used * unit = o.balance := by
  have h := (totalAtMost ok u p).2.1
  omega

theorem noExcess (o : Offer) (tooLarge : o.estimate > 436744) : ¬Allowed o := by
  intro ok
  have := gasRange ok
  omega

theorem threshold (o : Offer) :
    ceiling o ≤ feeCap ↔ price o ≤ feeCap / gas o := by
  rw [ceiling,Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le (by unfold gas extraGas; omega : 0 < gas o)).symm

theorem fullSize (o : Offer) (allGas : gas o = gasCap) :
    ceiling o ≤ feeCap ↔ price o ≤ 20000000000 := by
  rw [threshold,allGas]
  rfl

theorem exactBalance {o : Offer} (ok : Allowed o) :
    Allowed {o with balance := o.amount + ceiling o} ∧
    ¬Allowed {o with balance := o.amount + ceiling o - 1} := by
  simp only [Allowed,ceiling,gas,price,tip] at ok ⊢
  omega

end Ghost.Approval

#print axioms Ghost.Approval.limits
#print axioms Ghost.Approval.tipBound
#print axioms Ghost.Approval.gasRange
#print axioms Ghost.Approval.priced
#print axioms Ghost.Approval.machineBounds
#print axioms Ghost.Approval.totalAtMost
#print axioms Ghost.Approval.afterDebit
#print axioms Ghost.Approval.noExcess
#print axioms Ghost.Approval.threshold
#print axioms Ghost.Approval.fullSize
#print axioms Ghost.Approval.exactBalance
