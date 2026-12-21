import Capacity

namespace Ghost.Meter

-- Only the resource calculation changes. The sender retains the full
-- EIP-3529 refund. Count every fully charged ordinary return, including
-- calls whose effects a surrounding transaction subsequently reverts.
def credit (gross refund calls : Nat) :=
  min refund ((gross - calls * recommit) / refundDivisor)

def reserved (gross refund calls : Nat) :=
  gross - credit gross refund calls + calls * shortfall

-- All other work still gets its permitted share of the refund. No call
-- can return any part of its gross storage and event budget to the block.
theorem reserveAfterRefund {gross refund calls : Nat}
    (charged : calls * recommit ≤ gross) (cap : refund ≤ gross / refundDivisor) :
    let extra := refund - credit gross refund calls
    let other := gross - calls * recommit
    reserved gross refund calls = gross - refund + calls * shortfall + extra ∧
    extra ≤ calls * 6200 ∧ extra ≤ refund ∧
    calls * fullCharge + (other - other / refundDivisor) ≤ reserved gross refund calls ∧
    reserved gross refund calls ≤ gross + calls * shortfall ∧
    (calls = 0 → reserved gross refund calls = gross - refund) := by
  simp only [reserved, credit, refundDivisor, shortfall, recommit, fullCharge] at *
  omega

-- Keep the comparison local to each account transaction. A refund on
-- one transaction cannot release another transaction's return budget.
structure AccountGas where
  gross : Nat
  refund : Nat
  calls : Nat

def AccountGas.valid (b : AccountGas) : Prop :=
  b.calls * recommit ≤ b.gross ∧ b.refund ≤ b.gross / refundDivisor

def AccountGas.weight (b : AccountGas) := reserved b.gross b.refund b.calls

theorem reservedBlock {bills : List AccountGas} {actions inner : Nat}
    (valid : ∀ b ∈ bills, b.valid)
    (metered : inner * recommit ≤ actions * allowance)
    (fits : (bills.map AccountGas.weight).sum + actions * actionReserve ≤ blockLimit) :
    let count := (bills.map AccountGas.calls).sum
    count * fullCharge ≤ (bills.map AccountGas.weight).sum ∧ actions ≤ 1 ∧
    count + inner ≤ 115 ∧ (actions = 1 → count + inner ≤ 26) := by
  have covered : (bills.map AccountGas.calls).sum * fullCharge ≤ (bills.map AccountGas.weight).sum := by
    clear fits
    induction bills with
    | nil => simp
    | cons b bs ih =>
      have ok := valid b (by simp)
      have h := (reserveAfterRefund ok.1 ok.2).2.2.2.1
      have first : b.calls * fullCharge ≤ b.weight :=
        Nat.le_trans (Nat.le_add_right _ _) h
      have rest := ih (fun c hc => valid c (by simp [hc]))
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add first rest
  dsimp only
  refine ⟨covered, ?_⟩
  simp only [fullCharge, blockLimit, recommit, allowance, actionReserve,
    baseAction, stateReserve, stateAllowance, changeGas, shortfall] at *
  omega

-- Sufficient space for an indivisible authorization, with no other work
-- or with one unchanged policy action. Other validity conditions such as
-- nonce, base fee and expiry are separate.
theorem signedRoom {b : AccountGas} {gasLimit : Nat}
    (ok : b.valid) (within : b.gross ≤ gasLimit) :
    (gasLimit < 116 * recommit → b.weight ≤ blockLimit) ∧
    (gasLimit < 19 * recommit → b.weight + actionReserve ≤ blockLimit) := by
  have upper := (reserveAfterRefund ok.1 ok.2).2.2.2.2.1
  obtain ⟨charged,_⟩ := ok
  change b.weight ≤ b.gross + b.calls * shortfall at upper
  simp only [blockLimit, recommit, allowance, actionReserve, baseAction,
    stateReserve, stateAllowance, changeGas, shortfall, fullCharge] at *
  omega

end Ghost.Meter

#print axioms Ghost.Meter.reserveAfterRefund
#print axioms Ghost.Meter.reservedBlock
#print axioms Ghost.Meter.signedRoom
