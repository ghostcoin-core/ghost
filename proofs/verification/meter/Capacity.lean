import Reserve
import AccessRates

namespace Ghost.Meter
open Ghost.Escrow

-- Compare the native work with gross storage gas, ignoring refunds.
-- The VM storage quotes are a reference. The native has a flat charge.
def debitWord (prior next : Nat) : Nat :=
  if prior = next then readGas else if prior = 0 then firstDebitWord else changeGas

def actionEvent := logBase + 2 * topicCost + actionLogBytes * logByte

-- Two additional full slot reads (check and settle), one balance reread,
-- two registry words and the policy code hash. Count the full cold price
-- even if a preceding operation already loaded a word. This comparison
-- covers storage and events. It excludes the proof, tip and policy call.
def actionReads := (2 * debitSlots + 1 + 2) * readGas + coldAccount

def debitWork (a b : Words) (total amount : Nat) (closed : Bool) :=
  actionReads + actionEvent + (if closed then eventGas else 0) +
  debitWord total (total-amount) +
  debitWord a.w0 b.w0 + debitWord a.w1 b.w1 + debitWord a.w2 b.w2 +
  debitWord a.w3 b.w3 + debitWord a.w4 b.w4 + debitWord a.w5 b.w5 +
  debitWord a.w6 b.w6 + debitWord a.w7 b.w7

-- The first positive debit can create word three. It can also close the
-- slot, so all four metadata clears and the closing log must fit together.
theorem debitBound {s : Slot} {a : Action} {total : Nat}
    (v : Valid s) (ok : Checked s a) (backed : s.remaining ≤ total) :
    let u := step s a.request
    debitWork (encode s) (encode u) total a.debit (!u.active) ≤ 105486 := by
  have active := ok.affordable.1
  have pos : 0 < s.remaining := of_decide_eq_true (v.live.symm.trans active)
  have changed {x y : Nat} (positive : 0 < x) : debitWord x y ≤ 5000 := by
    simp only [debitWord,readGas,changeGas]
    split <;> first | omega | (split <;> omega)
  have metadata (x y : Nat) (clear : y = x ∨ y = 0) : debitWord x y ≤ 5000 := by
    simp only [debitWord,readGas,changeGas]
    split <;> first | omega | (split <;> omega)
  have kept : debitWord (encode s).w2 (encode (step s a.request)).w2 = readGas := by
    have same : (encode (step s a.request)).w2 = (encode s).w2 := by
      unfold step Escrow.settle
      split <;> rfl
    simp [same,debitWord]
  have created (x y : Nat) : debitWord x y ≤ 22100 := by
    simp only [debitWord,readGas,firstDebitWord,changeGas]
    split <;> first | omega | (split <;> omega)
  have tag : 0 < (encode s).w0 := by simp [encode,active]; omega
  have balance : 0 < (encode s).w1 := by
    have width := v.amount
    unfold amountBound at width
    simp only [encode]
    omega
  let t := encode (step s a.request)
  have h0 := changed (y := t.w0) tag
  have h1 := changed (y := t.w1) balance
  have h3 := created (encode s).w3 t.w3
  have h4 := metadata (encode s).w4 t.w4 (by unfold t step Escrow.settle; split; exact .inr rfl; exact .inl rfl)
  have h5 := metadata (encode s).w5 t.w5 (by unfold t step Escrow.settle; split; exact .inr rfl; exact .inl rfl)
  have h6 := metadata (encode s).w6 t.w6 (by unfold t step Escrow.settle; split; exact .inr rfl; exact .inl rfl)
  have h7 := metadata (encode s).w7 t.w7 (by unfold t step Escrow.settle; split; exact .inr rfl; exact .inl rfl)
  dsimp only [t] at h0 h1 h3 h4 h5 h6 h7
  have ht := changed (x := total) (y := total-a.debit) (by omega)
  have fixed : actionReads + actionEvent + eventGas = 46286 := by decide
  have reads : readGas = 2100 := by decide
  dsimp only [debitWork]
  rw [kept]
  split <;> omega

-- Stress comparison for an ordinary return. Replace the 428 useful input
-- bytes by the entire ABI call, the warm reread by a cold one, and the
-- warm call by a cold account access. Keep the deposit allowance intact.
def margin := (callBytes - inputBytes) * inputGas +
  (readGas - warmGas) + (coldAccount - warmGas)

theorem storageComparison {s : Slot} {amount total : Nat} (v : Valid s)
    (e : enabled s (.recommit amount)) (time : 0 < s.time) (backed : s.remaining ≤ total) :
    let u := step s (.recommit amount)
    let work := returnWork (encode s) (encode u) total amount (!u.active)
    work + margin ≤ fullCharge ∧ closingWork + margin = 258842 ∧
    coldRepeat = readGas + warmRepeat ∧ firstDebitWord = readGas + createGas ∧
    closingWork - 3 * changeGas + 3 * coldRepeat = 243510 ∧
    (∀ price, closingWork - 3 * changeGas + 3 * coldRepeat ≤ price →
      ¬ ∃ left, Run allowance (close beforeCancel price) left) := by
  have h := (returnBound v e time backed).1
  dsimp only at h ⊢
  refine ⟨?_,by decide,by decide,by decide,by decide,?_⟩
  · obtain ⟨small,full,_⟩ := trialBudget
    have extra : margin = 6932 := by decide
    rw [small,full] at h
    rw [extra,fullCharge]
    split at h <;> omega
  · intro rate covers
    rw [cancelRate]
    rw [show closingWork - 3 * changeGas + 3 * coldRepeat = 243510 by decide] at covers
    omega

-- A separate block capacity comparison, never a deduction from a signed
-- amount. Keep the original calls and debit. Reserve the difference on
-- every fully charged ordinary return, even on a reverted path. Actions
-- reserve for the largest number of such charges within their allowance.
def shortfall := fullCharge - recommit
def stateAllowance := 3 * changeGas
def stateReserve : Nat := 110000
def actionReserve := baseAction + (stateReserve - stateAllowance) +
  (allowance / recommit) * shortfall

theorem actionCapacity {calls gas : Nat}
    (metered : calls * recommit ≤ gas) (within : gas ≤ allowance) :
    calls ≤ 8 ∧ actionReserve = 25238536 ∧ actionReserve ≤ blockLimit ∧
    105486 ≤ stateReserve ∧
    baseAction - allowance - stateAllowance + stateReserve +
      (gas - calls * recommit) + calls * fullCharge ≤ actionReserve ∧
    Run allowance (close beforeCancel recommit) 215322 := by
  refine ⟨?_,by decide,by decide,by decide,?_,by rw [anyRecommit]; decide⟩
  all_goals
    simp only [actionReserve,stateReserve,stateAllowance,changeGas,baseAction,
      allowance,shortfall,recommit,fullCharge] at *
    omega

-- The capacity limit below is a condition on a candidate block. It is
-- separate from fees and imposes no rule on replay of existing blocks.
-- Counting only successful receipts would not establish the metering
-- premises. Refunds are capped on gross ordinary gas. The comparison
-- gives no refund on the reserve and none on the action.
theorem blockCapacity {prior priced gross refund actions inner : Nat}
    (billed : prior * recommit + priced * fullCharge ≤ gross)
    (capRefund : refund ≤ gross / refundDivisor)
    (metered : inner * recommit ≤ actions * allowance)
    (space : gross - refund + prior * shortfall + actions * actionReserve ≤ blockLimit) :
    actions ≤ 1 ∧ inner ≤ 8 * actions ∧
    (prior + priced) * appendCost ≤ gross - refund + prior * shortfall ∧
    prior + priced + inner ≤ 144 ∧
    (actions = 1 → prior + priced + inner ≤ 30) ∧
    (refund = 0 → prior + priced + inner ≤ 115 ∧
      (actions = 1 → prior + priced + inner ≤ 26)) := by
  rw [show actionReserve = 25238536 by decide] at space
  simp only [shortfall,recommit,fullCharge,appendCost,allowance,refundDivisor,blockLimit] at *
  omega

end Ghost.Meter

#print axioms Ghost.Meter.debitBound
#print axioms Ghost.Meter.storageComparison
#print axioms Ghost.Meter.actionCapacity
#print axioms Ghost.Meter.blockCapacity
