import ValuePolicy

namespace Ghost.ValueFlow

open Ghost.Opening (Holder CallsChecked Covered Operation lastFrame volume retiredBy)
open Ghost.Supply

-- Index a retained movement by the program it actually denotes. There is
-- no condition on a post-state observation in the constructor premises.
inductive Posted (xs : List Holder) : State → List Op → State → Prop
  | ordinary {K w f ops lost held slots}
      (checks : CallsChecked K w (ops.map Operation.call)) (cov : Covered xs f ops) :
    Posted xs (frameState f held slots lost) (batch f ops)
      (frameState (lastFrame f ops) held slots (lost + volume retiredBy f ops))
  | deposit {s : State} {payer amount} (source : payer ∈ xs)
      (enough : amount ≤ s.accounts payer) (room : s.pool.incoming + amount < 2^256) :
    Posted xs s (ValueFlow.deposit true payer amount) (privateDeposit s payer amount)
  | lock {s : State} {key} {entry : Escrow.Slot}
      (fresh : key ∉ Escrow.keys s.slots) (ok : Escrow.Valid (Escrow.initial entry))
      (cover : s.pool.outgoing + entry.locked ≤ s.pool.incoming)
      (room : s.pool.held + entry.locked < 2^256) :
    Posted xs s (ValueFlow.lock entry)
      (replacePool s (Escrow.enter s.pool entry) (⟨key,Escrow.initial entry⟩ :: s.slots))
  | slot {pre suf : Escrow.Slots} {b : Escrow.Book} {key entry r who amount fee lost wallets}
      (ok : Escrow.enabled entry r) (room : b.incoming + r.returned < 2^256)
      (inside : who ∈ xs) (d : Distribute entry r amount fee) :
    Posted xs ⟨wallets,b,pre ++ ⟨key,entry⟩ :: suf,lost⟩ (ValueFlow.slot entry r who amount)
      (disburse ⟨wallets,b,pre ++ ⟨key,entry⟩ :: suf,lost⟩
        (Escrow.post b entry r) (pre ++ ⟨key,Escrow.step entry r⟩ :: suf) who amount fee)
  | fee {s : State} {who total tip burn} (dest : who ∈ xs)
      (cover : s.pool.outgoing + total ≤ s.pool.incoming) (exactFee : total = tip + burn) :
    Posted xs s (charge who total tip) (hiddenFee s who total tip burn)
  | transfer {s : State} {payer who total tip burn} (src : payer ∈ xs) (dest : who ∈ xs)
      (enough : total ≤ s.accounts payer) (exactFee : total = tip + burn) :
    Posted xs s (send payer who total tip) (publicDebit s payer who total tip burn)
  | discarded (s : State) : Posted xs s [] s

variable {xs : List Holder} {s t u : State} {ps qs : List Op}

theorem admitted (h : Posted xs s ps t) : Move xs s t := by
  cases h with
  | ordinary a b => exact .ordinary a b
  | deposit a b c => exact .deposit a b c
  | lock a b c d => exact .lock a b c d
  | slot a b c d => exact .slot a b c d
  | fee a b c => exact .fee a b c
  | transfer a b c d => exact .transfer a b c d
  | discarded => exact .discarded _

theorem lower (h : Move xs s t) : ∃ ps, Posted xs s ps t := by
  cases h with
  | ordinary a b => exact ⟨_,.ordinary a b⟩
  | deposit a b c => exact ⟨_,.deposit a b c⟩
  | lock a b c d => exact ⟨_,.lock a b c d⟩
  | slot a b c d => exact ⟨_,.slot a b c d⟩
  | fee a b c => exact ⟨_,.fee a b c⟩
  | transfer a b c d => exact ⟨_,.transfer a b c d⟩
  | discarded => exact ⟨_,.discarded _⟩

theorem posting (start : Safe xs s) (h : Posted xs s ps t) :
    inspect (view s) ps = some (view t) := by
  cases h with
  | ordinary a b => exact frameExecution start a b
  | deposit a b c => exact funded true b (accountWord start a) c
  | lock _ _ c d => exact openingPost start c d
  | slot a b c d => exact slotPost start a b c d
  | fee a b c => exact feePost start a b c
  | transfer a b c d => exact sendPost start a b c d
  | discarded => rfl

inductive Program (xs : List Holder) : State → List Op → State → Prop
  | done (s) : Program xs s [] s
  | more {s t u ps qs} (h : Posted xs s ps t) (rest : Program xs t qs u) :
      Program xs s (ps ++ qs) u

theorem allAdmitted (h : Program xs s ps t) : Steps xs s t := by
  induction h with
  | done => exact .done _
  | more first _ ih => exact .more (admitted first) ih

theorem lowerAll (h : Steps xs s t) : ∃ ps, Program xs s ps t := by
  induction h with
  | done => exact ⟨_,.done _⟩
  | more first _ ih =>
    obtain ⟨_,p⟩ := lower first
    obtain ⟨_,q⟩ := ih
    exact ⟨_,.more p q⟩

theorem programs (left : Program xs s ps t) (right : Program xs t qs u) :
    Program xs s (ps ++ qs) u := by
  induction left with
  | done => exact right
  | more first _ ih =>
    rw [List.append_assoc]
    exact .more first (ih right)

theorem program (start : Safe xs s) (p : Program xs s ps t) :
    inspect (view s) ps = some (view t) := by
  induction p with
  | done => rfl
  | more first _ ih =>
    exact sequence (posting start first) (ih ((oneMove start (admitted first)).safe start))

#print axioms admitted
#print axioms lower
#print axioms posting
#print axioms allAdmitted
#print axioms lowerAll
#print axioms programs
#print axioms program

end Ghost.ValueFlow
