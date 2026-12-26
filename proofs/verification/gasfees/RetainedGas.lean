import Settlement
import Moves

namespace Ghost.GasFees

open Ghost.Opening (Holder Wallets debit credit creditTwice sumDebit sumCredit totalOf)
open Ghost.Supply (State stock Safe Unchanged Steps sequenceCovered accountWord)

-- The prepayment is outside the VM's snapshot. It stays reserved until
-- settlement, including when the VM restores the entire call frame.
def reserve (s : State) (payer : Holder) (o : Offer) : State :=
  {s with accounts := debit s.accounts payer (prepay o)}

def settle (s : State) (payer beneficiary : Holder) (o : Offer) (u : Usage) : State :=
  {s with
    accounts := credit (credit s.accounts payer (returnValue o u)) beneficiary (reward o u)
    retired := s.retired + burned o u}

variable {xs : List Holder} {s middle : State} {payer beneficiary : Holder}
  {o : Offer} {u : Usage} {pool : Nat}

theorem reserveSafe (start : Safe xs s) (src : payer ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) :
    Safe xs (reserve s payer o) ∧
    stock xs (reserve s payer o) + prepay o = stock xs s := by
  have amount := (prepaidWithRoom ok).1
  have change := sumDebit start.distinct src s.accounts (v := prepay o) (by omega)
  have eq : stock xs (reserve s payer o) + prepay o = stock xs s := by
    simp only [stock, reserve]
    omega
  have bound := start.bound
  exact ⟨⟨start.distinct, start.backed, by omega⟩, eq⟩

-- The two AddBalance calls credit exactly their named recipients, including
-- when the addresses coincide or another account changed during execution.
theorem settleAt (s : State) (payer beneficiary : Holder) (o : Offer) (u : Usage)
    (k : Holder) :
    (settle s payer beneficiary o u).accounts k =
      s.accounts k + (if k = payer then returnValue o u else 0) +
        (if k = beneficiary then reward o u else 0) := creditTwice _ _ _ _ _ _

-- Arbitrary retained ledger operations may occur after prepayment. The
-- existing sequence theorem supplies their stock and backing invariants.
theorem retained (start : Safe xs s) (src : payer ∈ xs) (dest : beneficiary ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (valid : u.left ≤ o.limit)
    (vm : Steps xs (reserve s payer o) middle) :
    Unchanged xs s (settle middle payer beneficiary o u) := by
  obtain ⟨safe, amount⟩ := reserveSafe start src ok
  have frame := sequenceCovered safe vm
  have same := frame.equal
  have paid := refundAndFee ok.baseBound valid
  have back := sumCredit start.distinct src middle.accounts (returnValue o u)
  have tip := sumCredit start.distinct dest
    (credit middle.accounts payer (returnValue o u)) (reward o u)
  have loss := frame.retired
  refine ⟨?_, ?_, frame.backed⟩
  · unfold stock at *
    simp only [settle]
    omega
  · change s.retired ≤ middle.retired at loss
    exact Nat.le_trans loss (Nat.le_add_right _ _)

-- Checking only the operands of uint256.Mul would miss a wrap in AddBalance.
-- The final stock bound also bounds the intermediate account after the refund.
theorem creditWords (start : Safe xs s) (src : payer ∈ xs) (dest : beneficiary ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (valid : u.left ≤ o.limit)
    (vm : Steps xs (reserve s payer o) middle) :
    middle.accounts payer + returnValue o u < 2^256 ∧
    (credit middle.accounts payer (returnValue o u)) beneficiary + reward o u < 2^256 ∧
    ∀ k ∈ xs, (settle middle payer beneficiary o u).accounts k < 2^256 := by
  have ending := (retained start src dest ok valid vm).safe start
  refine ⟨?_, ?_, fun _ inside => accountWord ending inside⟩
  · have bound := accountWord ending src
    rw [settleAt, if_pos rfl] at bound
    omega
  · have bound := accountWord ending dest
    simpa only [settle, credit, Ghost.Opening.updated, if_pos rfl] using bound

end Ghost.GasFees

#print axioms Ghost.GasFees.reserveSafe
#print axioms Ghost.GasFees.settleAt
#print axioms Ghost.GasFees.retained
#print axioms Ghost.GasFees.creditWords
