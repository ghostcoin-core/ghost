import Forks
import StockRows

namespace Ghost.Stock
open Ghost.Opening Ghost.Supply Samples
set_option synthInstance.maxSize 512
set_option maxRecDepth 8192

/-- Posting-level comparison. Public balances start at zero after
    funding so the last two columns are deltas, excluding subsidy. -/
def inputs : Inventory := ⟨[input],2⟩
def initialBooks := genesis (fun k => if k = sender then input + nodeReserve * 2 else 0)
def start := privateDeposit (privateDeposit
  (privateDeposit initialBooks sender input) sender nodeReserve) sender nodeReserve
def paid := hiddenFee (hiddenFee start sender Samples.amount Samples.amount 0) producer coinFee coinTip coinBurn
def reserveSlot := {lockedSlot with locked := locked}
def reserved := hiddenFee (lockedState start underKey reserveSlot) producer policyFee policyTip policyBurn
def resolve (s : State) :=
  hiddenFee s producer nodeReserve docTip (docBurn + (nodeReserve - docFee))
def observe (s : State) : Row :=
  (s.pool.incoming,s.pool.outgoing,s.pool.held,s.accounts sender,s.accounts producer)

theorem fundingWitness : Path holders initialBooks empty start inputs := by
  refine Path.more (.fund (payer := sender) (v := input) (k := .coinV2)
    (by decide) (by decide) (by decide)) ?_
  refine Path.more (.fund (payer := sender) (v := 0) (k := .dataV2)
    (by decide) (by decide) (by decide)) ?_
  exact Path.more (.fund (payer := sender) (v := 0) (k := .dataV2)
    (by decide) (by decide) (by decide)) (.done _ _)

theorem paymentWitness : Change holders start inputs paid ⟨[change],2⟩ := by
  exact .payout (input := input) (change := change)
    (.use [] [] 2 input change) (by decide) (by decide) (by decide) (by decide)

theorem policyWitness : Change holders start inputs reserved ⟨[],2⟩ := by
  refine Change.lock (entry := reserveSlot) (key := underKey) (input := input)
    (change := 0) (by decide) (Escrow.opened ?_ ?_) (by decide)
    (.use [] [] 2 input 0) (by decide) (by decide) (by decide)
  · decide
  · unfold Escrow.Fits
    decide

theorem resolveWitness (s : State) (cs : List Nat) (n : Nat) :
    Change holders s ⟨cs,n+1⟩ (resolve s) ⟨cs,n⟩ :=
  .document (fee := docFee) (burn := docBurn) (by decide) (by decide) (by decide)

theorem finishDocs {s cs} (h : Change holders start inputs s ⟨cs,2⟩) :
    Path holders initialBooks empty (resolve (resolve s)) ⟨cs,0⟩ := by
  have tail : Path holders start inputs (resolve (resolve s)) ⟨cs,0⟩ :=
    .more h (.more (resolveWitness s cs 1)
      (.more (resolveWitness (resolve s) cs 0) (.done _ _)))
  have join {s t u i j k} (a : Path holders s i t j) (b : Path holders t j u k) :
      Path holders s i u k := by
    induction a with
    | done => exact b
    | more step _ ih => exact .more step (ih b)
  exact join fundingWitness tail

theorem ledgerTotal {s cs} (h : Change holders start inputs s ⟨cs,2⟩) :
    let t := resolve (resolve s)
    t.pool.incoming - t.pool.outgoing = cs.sum ∧
    live holders t ⟨cs,0⟩ + t.retired = input + nodeReserve * 2 := by
  have safe : Safe holders initialBooks :=
    fromNothing _ _ distinct (by unfold totalOf; decide)
  have a := eraseMany safe (by simp [Balanced,initialBooks,genesis,empty,total,coins,dataHeld])
    (finishDocs h)
  have b := sequenceCovered safe a.1
  have back := a.2
  simp only [Balanced,total,coins,dataHeld,Nat.mul_zero,Nat.add_zero] at back
  have eq := spendable (b.safe safe)
  rw [b.equal] at eq
  have init : stock holders initialBooks = input + nodeReserve * 2 := by
    unfold stock totalOf
    decide
  rw [init] at eq
  have diff := congrArg (fun n => n - (resolve (resolve s)).pool.outgoing) back
  simp only [Nat.add_sub_cancel_left] at diff
  refine ⟨diff,?_⟩
  simp only [live,coins,dataHeld,Nat.mul_zero,Nat.add_zero,diff] at eq ⊢
  exact eq

theorem coinValue :
    (resolve (resolve paid)).pool.incoming - (resolve (resolve paid)).pool.outgoing = change :=
  (ledgerTotal paymentWitness).1

theorem lockValue :
    (resolve (resolve reserved)).pool.incoming - (resolve (resolve reserved)).pool.outgoing = 0 ∧
    (resolve (resolve reserved)).pool.held = locked :=
  ⟨(ledgerTotal policyWitness).1,rfl⟩

theorem measuredPayout :
    observe paid = direct ∧ observe (resolve paid) = directDoc1 ∧
    observe (resolve (resolve paid)) = directDoc2 ∧ observe paid = bundled ∧
    observe (resolve paid) = bundledDoc1 ∧ observe (resolve (resolve paid)) = bundledDoc2 := by
  decide

theorem measuredPolicy :
    observe reserved = held ∧ observe (resolve reserved) = heldDoc1 ∧
    observe (resolve (resolve reserved)) = heldDoc2 := by
  decide

theorem measuredRollback :
    observe start = funded ∧ observe start = directUndo ∧
    observe start = bundledUndo ∧ observe start = heldUndo := by
  decide

end Ghost.Stock

#print axioms Ghost.Stock.fundingWitness
#print axioms Ghost.Stock.paymentWitness
#print axioms Ghost.Stock.policyWitness
#print axioms Ghost.Stock.resolveWitness
#print axioms Ghost.Stock.finishDocs
#print axioms Ghost.Stock.ledgerTotal
#print axioms Ghost.Stock.coinValue
#print axioms Ghost.Stock.lockValue
#print axioms Ghost.Stock.measuredPayout
#print axioms Ghost.Stock.measuredPolicy
#print axioms Ghost.Stock.measuredRollback
