import Charges
import Ordinary

namespace Ghost.Supply

open Ghost.Journal Ghost.Opening

/-- Only retained effects occur in this list. A failed inner action call
can leave its prior debit here, while an outer rollback leaves neither. -/
inductive Move (xs : List Holder) : State → State → Prop
  | ordinary {K w f ops lost held slots}
      (checks : CallsChecked K w (ops.map Operation.call)) (cover : Covered xs f ops) :
    Move xs (frameState f held slots lost)
      (frameState (lastFrame f ops) held slots (lost + volume retiredBy f ops))
  | deposit {s : State} {payer amount} (source : payer ∈ xs)
      (funded : amount ≤ s.accounts payer) (room : s.pool.incoming + amount < 2^256) :
    Move xs s (privateDeposit s payer amount)
  | lock {s : State} {key} {entry : Escrow.Slot}
      (fresh : key ∉ Escrow.keys s.slots) (ok : Escrow.Valid (Escrow.initial entry))
      (cover : s.pool.outgoing + entry.locked ≤ s.pool.incoming)
      (room : s.pool.held + entry.locked < 2^256) :
    Move xs s (replacePool s (Escrow.enter s.pool entry) (⟨key,Escrow.initial entry⟩ :: s.slots))
  | slot {pre suf : Escrow.Slots} {b : Escrow.Book} {key entry r who amount fee lost wallets}
      (ok : Escrow.enabled entry r) (room : b.incoming + r.returned < 2^256)
      (inBook : who ∈ xs) (d : Distribute entry r amount fee) :
    Move xs ⟨wallets,b,pre ++ ⟨key,entry⟩ :: suf,lost⟩
      (disburse ⟨wallets,b,pre ++ ⟨key,entry⟩ :: suf,lost⟩
        (Escrow.post b entry r) (pre ++ ⟨key,Escrow.step entry r⟩ :: suf) who amount fee)
  | fee {s : State} {who total tip burn} (dest : who ∈ xs)
      (cover : s.pool.outgoing + total ≤ s.pool.incoming)
      (exactFee : total = tip + burn) :
    Move xs s (hiddenFee s who total tip burn)
  | transfer {s : State} {payer who total tip burn} (src : payer ∈ xs) (dest : who ∈ xs)
      (funded : total ≤ s.accounts payer) (exactFee : total = tip + burn) :
    Move xs s (publicDebit s payer who total tip burn)
  | discarded (s : State) : Move xs s s

inductive Steps (xs : List Holder) : State → State → Prop
  | done (s) : Steps xs s s
  | more {s t u} (move : Move xs s t) (later : Steps xs t u) : Steps xs s u

variable {xs : List Holder} {s t u : State}

theorem oneMove (valid : Safe xs s) (h : Move xs s t) : Unchanged xs s t := by
  cases h with
  | ordinary a b => exact ordinaryBatch valid a b
  | deposit a b c => exact fundReserve valid a b c
  | lock a b c d => exact newSlot valid a b c d
  | slot a b c d => exact fromSlot valid a b c d
  | fee a b c => exact policyCharge valid a b c
  | transfer a b c d => exact publicCharge valid a b c d
  | discarded => exact ⟨rfl, Nat.le_refl _, valid.backed⟩

theorem sequenceCovered (valid : Safe xs s) (h : Steps xs s t) : Unchanged xs s t := by
  induction h with
  | done => exact ⟨rfl, Nat.le_refl _, valid.backed⟩
  | more step _ ih =>
    have a := oneMove valid step
    exact a.trans (ih (a.safe valid))

theorem combineSteps (a : Steps xs s t) (b : Steps xs t u) : Steps xs s u := by
  induction a with
  | done => exact b
  | more h _ ih => exact .more h (ih b)

end Ghost.Supply

#print axioms Ghost.Supply.oneMove
#print axioms Ghost.Supply.sequenceCovered
#print axioms Ghost.Supply.combineSteps
