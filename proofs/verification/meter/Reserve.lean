import Action
import Balance
import MaxRate
import Resources

namespace Ghost.Meter
open Ghost.Escrow

-- Read a word once and charge a change once, with no clearing refund.
-- New writes are included here so a bound cannot assume them away.
def wordWork (old next : Nat) : Nat :=
  if next = old then readGas else if old = 0 then createGas else changeGas

def eventGas := logBase + 2 * topicCost + 32 * logByte

-- The deposit allowance includes its own event, the coin append and total
-- in. The return also accesses nine distinct words, rereads the balance,
-- pays for the call and input, and emits one or two additional events.
def returnWork (a b : Words) (total amount : Nat) (closed : Bool) :=
  appendCost + 2 * warmGas + inputBytes * inputGas +
  wordWork total (total-amount) +
  wordWork a.w0 b.w0 + wordWork a.w1 b.w1 + wordWork a.w2 b.w2 +
  wordWork a.w3 b.w3 + wordWork a.w4 b.w4 + wordWork a.w5 b.w5 +
  wordWork a.w6 b.w6 + wordWork a.w7 b.w7 +
  (if closed then 2 else 1) * eventGas

def closingWork := appendCost + 2 * warmGas + inputBytes * inputGas +
  8 * changeGas + readGas + 2 * eventGas
def partialWork := appendCost + 2 * warmGas + inputBytes * inputGas +
  3 * changeGas + 6 * readGas + eventGas

-- The nonzero time is important. Word two can otherwise require creating
-- a new word on the first return. The totals word backs at least this slot.
theorem returnBound {s : Slot} {amount total : Nat} (v : Valid s)
    (e : enabled s (.recommit amount)) (time : 0 < s.time) (backed : s.remaining ≤ total) :
    let u := step s (.recommit amount)
    let work := returnWork (encode s) (encode u) total amount (!u.active)
    work ≤ (if amount = s.remaining then closingWork else partialWork) ∧ work ≤ trialCharge := by
  have funded : 0 < total := by
    have yes : amount ≤ s.remaining := e.2.1
    have lo : 1 ≤ amount := e.2.2
    omega
  have populated (a b : Nat) (old : 0 < a) : wordWork a b ≤ 5000 := by
    simp only [wordWork, readGas, createGas, changeGas]
    split <;> first | omega | (split <;> omega)
  have clear (a : Nat) : wordWork a 0 ≤ 5000 := by
    simp only [wordWork, readGas, createGas, changeGas]
    split <;> first | omega | (split <;> omega)
  have unchanged (a : Nat) : wordWork a a = 2100 := by simp [wordWork, readGas]
  have live : 0 < (encode s).w0 := by simp [encode, e.1]; omega
  have balance : 0 < (encode s).w1 := by
    have range := v.amount
    unfold amountBound at range
    simp only [encode]
    omega
  have opening : 0 < (encode s).w2 := by
    have width := v.widths.2.2.1
    simp only [encode]
    omega
  have ht := populated _ (total-amount) funded
  have h1 := populated _ (encode (step s (.recommit amount))).w1 balance
  have h2 := populated _ (encode (step s (.recommit amount))).w2 opening
  have h3 : (encode (step s (.recommit amount))).w3 = (encode s).w3 := by
    unfold step Escrow.settle
    split <;> rfl
  dsimp only
  rw [returnWork,h3,unchanged]
  by_cases full : amount = s.remaining
  · have off := (stateAfter v e).mpr full
    obtain ⟨a,b,c,d⟩ := (preserved v e).closed off
    have h0 := populated _ (encode (step s (.recommit amount))).w0 live
    have h4 := clear (encode s).w4
    have h5 := clear (encode s).w5
    have h6 := clear (encode s).w6
    have h7 := clear (encode s).w7
    rw [show (encode (step s (.recommit amount))).w4 = 0 from a,
        show (encode (step s (.recommit amount))).w5 = 0 from b,
        show (encode (step s (.recommit amount))).w6 = 0 from c,
        show (encode (step s (.recommit amount))).w7 = 0 from d, off, if_pos full]
    simp only [closingWork,appendCost,warmGas,inputBytes,inputGas,changeGas,readGas,trialCharge,
      eventGas,logBase,topicCost,logByte,Bool.not_false,ite_true]
    omega
  · have positive : s.remaining - amount ≠ 0 := by
      have le : amount ≤ s.remaining := e.2.1
      omega
    have keeps : step s (.recommit amount) = move s (.recommit amount) :=
      if_neg (show (move s (.recommit amount)).remaining ≠ 0 from positive)
    rw [keeps] at h1 h2 ⊢
    rw [if_neg full,show (move s (.recommit amount)).active = true from e.1]
    simp only [show (encode (move s (.recommit amount))).w0 = (encode s).w0 from rfl,
      show (encode (move s (.recommit amount))).w4 = (encode s).w4 from rfl,
      show (encode (move s (.recommit amount))).w5 = (encode s).w5 from rfl,
      show (encode (move s (.recommit amount))).w6 = (encode s).w6 from rfl,
      show (encode (move s (.recommit amount))).w7 = (encode s).w7 from rfl,unchanged,
      partialWork,appendCost,warmGas,inputBytes,inputGas,changeGas,readGas,trialCharge,
      eventGas,logBase,topicCost,logByte,Bool.not_true,Bool.false_eq_true,ite_false]
    omega

-- The last call in the measured trial uses the same bytecode prefix.
-- Check the trace, including forwarding, before applying its cost model.
set_option maxHeartbeats 5000000 in
theorem trialTrace :
    recorded false 0 trialAllowance trial 8322 = true ∧
    (trial.filter native).map Step.spent = [marker,settle,trialCharge] ∧
    (trial.filter native).getLast?.map Step.sent = some 257255 ∧
    priced trial = close beforeCancel trialCharge := by decide +kernel

theorem trialBudget :
    partialWork = 236029 ∧ closingWork = 251910 ∧ closingWork + 1090 = trialCharge ∧
    (∀ price, closingWork ≤ price → ¬∃ left, Run allowance (close beforeCancel price) left) ∧
    trialAction = baseAction + (trialAllowance - allowance) ∧
    Run trialAllowance (priced trial) 8322 := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, ?_⟩
  · intro price covers
    rw [cancelRate]
    rw [show closingWork = 251910 by decide] at covers
    omega
  · rw [trialTrace.2.2.2,exactRun,close,joinNeed,joinExpense,need,expense,
        totals.1,totals.2.2.1,totals.2.2.2.1,totals.2.2.2.2.1]
    decide

-- Ordinary account gas is counted before subtracting its refund. Actions
-- retain the whole outer fee. A native paid inside an action is not charged
-- to the block a second time. Other work can only consume more block gas.
theorem blockBound {ordinary gross refund actions inner : Nat}
    (charged : ordinary * trialCharge ≤ gross)
    (capped : refund ≤ gross / refundDivisor)
    (calls : inner * trialCharge ≤ actions * trialAllowance)
    (fits : gross - refund + actions * trialAction ≤ blockLimit) :
    actions ≤ 1 ∧ inner ≤ actions ∧
    ordinary * appendCost ≤ gross - refund ∧
    ordinary + inner ≤ 148 ∧ (actions = 1 → ordinary + inner ≤ 33) ∧
    (refund = 0 → ordinary + inner ≤ 118 ∧ (actions = 1 → ordinary + inner ≤ 27)) := by
  simp only [trialCharge,trialAllowance,trialAction,refundDivisor,blockLimit,appendCost] at *
  omega

-- Keep all signed inputs fixed. Only the split of an existing debit
-- between burn and tip can change when the base fee or schedule changes.
def repriced (a : Action) (base : Nat) : Action :=
  {a with burn := trialAction * base, tip := a.debit - trialAction * base}

theorem debitWindow {s : Slot} {a : Action} {base : Nat}
    (ok : Checked s a) (fee : a.burn = baseAction * base) :
    (Checked s (repriced a base) ↔ 15000 * base ≤ a.tip) ∧
    (∀ next, Checked s (repriced a next) ↔ next ≤ a.debit / trialAction) ∧
    (∀ next, step s (repriced a next).request = step s a.request) := by
  have gap := ok.covers
  have change := ok.reward
  constructor
  · constructor
    · intro paid
      have h := paid.covers
      simp only [repriced,trialAction,baseAction] at h fee
      omega
    · intro enough
      refine ⟨ok.affordable, ?_, rfl⟩
      simp only [repriced,trialAction,baseAction] at fee ⊢
      omega
  refine ⟨?_,fun _ => rfl⟩
  intro next
  rw [Nat.le_div_iff_mul_le (by decide : 0 < trialAction),Nat.mul_comm next]
  exact ⟨fun h => h.covers, fun h => ⟨ok.affordable,h,rfl⟩⟩

-- For an active fee market, a parent can decrease the fee by at most
-- floor(fee / 8). Check the division order used by CalcBaseFee. Equal
-- load leaves it alone and higher load adds at least one.
def nextBase (fee : Nat) (load : Nat × Nat) :=
  let target := load.1
  let used := load.2
  if target = used then fee
  else if target < used then fee + max 1 (fee * (used - target) / target / baseDivisor)
  else fee - fee * (target - used) / target / baseDivisor

-- Even repeated empty blocks cannot make an exact old debit at seven
-- affordable under the higher schedule. This concerns the fee check only.
theorem minimumDebit {fee : Nat} (floor : 7 ≤ fee) (loads : List (Nat × Nat)) :
    7 ≤ loads.foldl nextBase fee ∧
    baseAction * 7 < trialAction * loads.foldl nextBase fee := by
  have stays : 7 ≤ loads.foldl nextBase fee := by
    induction loads generalizing fee with
    | nil => exact floor
    | cons load rest ih =>
      apply ih
      have cap : fee * (load.1 - load.2) / load.1 ≤ fee := by
        apply Nat.div_le_of_le_mul
        rw [Nat.mul_comm load.1]
        exact Nat.mul_le_mul_left fee (Nat.sub_le _ _)
      simp only [nextBase,baseDivisor]
      split
      · exact floor
      split <;> omega
  exact ⟨stays, by simp only [baseAction,trialAction]; omega⟩

-- A positive debit that leaves funds and an immediate full return of the
-- same slot both change three of the same words. No storage credit is
-- assumed for a partial return, a different marker or an unpaid action.
theorem repeatedWrites {s : Slot} {a : Action} {total : Nat}
    (v : Valid s) (ok : Checked s a) (fee : 0 < a.debit)
    (left : a.debit < s.remaining) (backed : s.remaining ≤ total) :
    let mid := step s a.request
    let last := step mid (.recommit mid.remaining)
    enabled mid (.recommit mid.remaining) ∧
    ((encode s).w0 ≠ (encode mid).w0 ∧ (encode mid).w0 ≠ (encode last).w0) ∧
    ((encode s).w1 ≠ (encode mid).w1 ∧ (encode mid).w1 ≠ (encode last).w1) ∧
    (total ≠ total - a.debit ∧ total - a.debit ≠ total - a.debit - mid.remaining) := by
  let mid := step s a.request
  let last := step mid (.recommit mid.remaining)
  have m : Valid mid := preserved v ok.affordable
  have bal : mid.remaining + a.debit = s.remaining := (effects ok.affordable).remaining
  have nonce : mid.nonce = s.nonce + 1 := (effects ok.affordable).nonce
  have positive : 0 < mid.remaining := by omega
  have live : mid.active = true := m.live.trans (decide_eq_true positive)
  have can : enabled mid (.recommit mid.remaining) := ⟨live,Nat.le_refl _,positive⟩
  have ended : last.active = false := (stateAfter m can).mpr rfl
  have f : Valid last := preserved m can
  have spent : last.remaining + mid.remaining = mid.remaining := (effects can).remaining
  have wordZero {x y : Slot} (vx : Valid x) (vy : Valid y)
      (eq : (encode x).w0 = (encode y).w0) : x.nonce = y.nonce ∧ x.active = y.active := by
    rw [← readBack vx,← readBack vy]
    simp only [decode,eq,and_self]
  have wordOne {x y : Slot} (vx : Valid x) (vy : Valid y)
      (eq : (encode x).w1 = (encode y).w1) : x.remaining = y.remaining := by
    rw [← readBack vx,← readBack vy]
    simp only [decode,eq]
  refine ⟨can,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro eq
    have same := (wordZero v m eq).1
    omega
  · intro eq
    exact Bool.false_ne_true (ended.symm.trans ((wordZero m f eq).2.symm.trans live))
  · intro eq
    have same := wordOne v m eq
    omega
  · intro eq
    have same := wordOne m f eq
    omega
  · change total ≠ total - a.debit ∧ total - a.debit ≠ total - a.debit - mid.remaining
    omega

-- A separate comparison prices three repeated writes at a variable
-- marginal cost. This is a condition on a pricing model, not evidence
-- that any particular marginal cost is safe for a live chain.
theorem originalAllowance (repeatCost : Nat) :
    let adjusted := closingWork - 3 * changeGas + 3 * repeatCost
    (adjusted ≤ 240000 ↔ repeatCost ≤ 1030) ∧
    ((∃ price left, adjusted ≤ price ∧ Run allowance (close beforeCancel price) left) ↔
     repeatCost ≤ 1859) ∧ Run allowance (close beforeCancel 240000) 6322 := by
  dsimp only
  have ceiling : closingWork = 251910 := by decide
  rw [ceiling,changeGas]
  refine ⟨by omega,?_,by rw [anyRecommit]; decide⟩
  constructor
  · rintro ⟨price,left,enough,run⟩
    have fits := (cancelRate price).mp ⟨left,run⟩
    omega
  · intro ok
    refine ⟨242489,3833,by omega,lastRate.1⟩

end Ghost.Meter

#print axioms Ghost.Meter.returnBound
#print axioms Ghost.Meter.trialTrace
#print axioms Ghost.Meter.trialBudget
#print axioms Ghost.Meter.blockBound
#print axioms Ghost.Meter.debitWindow
#print axioms Ghost.Meter.minimumDebit
#print axioms Ghost.Meter.repeatedWrites
#print axioms Ghost.Meter.originalAllowance
