import PrivateSupply

namespace Ghost.PrivateSettlement

open Ghost.Opening (Input Use Verified Holder FeeAccepted budget)
open Ghost.NoteStock (Book Note edit takeNote replace)

-- The opening index and marker labels are proof bookkeeping. Neither mapping
-- is available to a public observer of the chain.
structure Labels where
  name : Input → Nat
  mark : Spend.Slot → Nat

def fromUse (labels : Labels) (a : Use) (output ref : Nat) : Withdrawal :=
  ⟨labels.name a.input, labels.mark a.win.slot, ⟨output,a.change⟩,
    BitVec.ofNat 160 a.packet.recipient, a.packet.out, a.packet.fee, ref⟩

variable {K : Opening.Hash} {a b : Use} {labels : Labels} {next ref base : Nat}

theorem sameInput (va : Verified K a) (vb : Verified K b) (same : a.input = b.input)
    (newA newB refA refB : Nat) :
    (fromUse labels a newA refA).marker = (fromUse labels b newB refB).marker ∧
    (fromUse labels a newA refA).input = (fromUse labels b newB refB).input := by
  exact ⟨congrArg labels.mark (Opening.sameSlot va vb same), congrArg labels.name same⟩

theorem coinBudget (ok : Verified K a) (coin : a.action = .coin) :
    a.input.value = a.packet.out + a.packet.fee + a.change := by
  have eq := (budget ok).2.1
  have kind : a.kind = .coinV2 := by simp [Use.kind,coin]
  rw [Use.debit,kind] at eq
  exact eq.symm

theorem feeAgreement (coin : a.action = .coin) (ok : FeeAccepted a ref base) :
    (fromUse labels a next ref).burn base = Opening.burn a ref base ∧
    (fromUse labels a next ref).tip base = Opening.tip a ref base ∧
    a.packet.fee = Quote.pageFee ref Opening.gasCoin := by
  have gas : a.gas = Opening.gasCoin := by simp [Use.gas,Use.kind,coin]
  have price := ok.window
  simp only [Opening.quote,Opening.basePart,gas,Opening.price] at price
  refine ⟨?_,?_,?_⟩
  · simp [fromUse,Withdrawal.burn,Opening.burn,gas]
  · simp [fromUse,Withdrawal.tip,Withdrawal.burn,Opening.tip,Opening.burn,gas]
  · rw [Quote.computed]
    exact price.symm

theorem fromVerified {stock : Book} {input : Note} {rest : List Note}
    (ok : Verified K a) (coin : a.action = .coin)
    (pick : takeNote (labels.name a.input) stock.live = some (input,rest))
    (amount : input.amount = a.input.value) (fresh : next ∉ stock.issued)
    (unused : labels.mark a.win.slot ∉ stock.markers) :
    edit stock (fromUse labels a next ref).changeOp =
      some (replace stock (labels.name a.input) (labels.mark a.win.slot)
        ⟨next,a.change⟩ rest) := by
  have split := amount.trans (coinBudget ok coin)
  simp only [Withdrawal.changeOp,fromUse,edit,pick]
  exact if_pos ⟨unused,fresh,split⟩

theorem sameOpeningRefused {before after later : Book} {ds : List NoteStock.Change}
    (va : Verified K a) (vb : Verified K b) (same : a.input = b.input)
    (ok : NoteStock.Sound before)
    (first : edit before (fromUse labels a next ref).changeOp = some after)
    (suffix : NoteStock.changes after ds = some later) (other another : Nat) :
    edit later (fromUse labels b other another).changeOp = none := by
  have h := (sameInput (labels := labels) va vb same next other ref another).1
  have kept := (NoteStock.persists (NoteStock.step ok first).valid suffix).2.1
  have marker := kept _ (NoteStock.recorded first).2.1
  rw [h] at marker
  exact NoteStock.markerTaken marker

#print axioms sameInput
#print axioms coinBudget
#print axioms feeAgreement
#print axioms fromVerified
#print axioms sameOpeningRefused

end Ghost.PrivateSettlement
