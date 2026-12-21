import Tracking

namespace Ghost.Stock
open Ghost.Opening Ghost.Journal Ghost.Supply

def lockedState (s : State) (key : Nat) (e : Escrow.Slot) :=
  replacePool s (Escrow.enter s.pool e) (⟨key,Escrow.initial e⟩ :: s.slots)

/-- Group the postings for one note. A public payment and the fee
    share one input even when the fee recipient is also the payee.
    A batch uses these effects for the ordered individual openings.
    The relation covers retained changes only. -/
inductive Change (xs : List Holder) : State → Inventory → State → Inventory → Prop
  | ordinary {K w f ops lost held slots i j}
      (checks : CallsChecked K w (ops.map Operation.call)) (cover : Covered xs f ops)
      (trace : Track f i ops j) :
    Change xs (frameState f held slots lost) i
      (frameState (lastFrame f ops) held slots (lost + volume retiredBy f ops)) j
  | fund {s : State} {payer v k i} (source : payer ∈ xs)
      (funded : cost v k ≤ s.accounts payer)
      (room : s.pool.incoming + cost v k < 2^256) :
    Change xs s i (privateDeposit s payer (cost v k)) (deposit i v k)
  | lock {s : State} {key} {entry : Escrow.Slot} {i j input change miner fee tip burn}
      (fresh : key ∉ Escrow.keys s.slots) (ok : Escrow.Valid (Escrow.initial entry))
      (room : s.pool.held + entry.locked < 2^256)
      (source : Exchange i input change j)
      (split : input = change + entry.locked + fee)
      (dest : miner ∈ xs) (charge : fee = tip + burn) :
    Change xs s i (hiddenFee (lockedState s key entry) miner fee tip burn) j
  | slot {pre suf : Escrow.Slots} {b : Escrow.Book}
      {key entry r who amount fee lost wallets i}
      (ok : Escrow.enabled entry r) (room : b.incoming + r.returned < 2^256)
      (inBook : who ∈ xs) (d : Distribute entry r amount fee) :
    Change xs ⟨wallets,b,pre ++ ⟨key,entry⟩ :: suf,lost⟩ i
      (disburse ⟨wallets,b,pre ++ ⟨key,entry⟩ :: suf,lost⟩
        (Escrow.post b entry r) (pre ++ ⟨key,Escrow.step entry r⟩ :: suf) who amount fee)
      (add i r.returned)
  | payout {s : State} {i j input change payee miner amount fee tip burn}
      (source : Exchange i input change j)
      (split : input = change + amount + fee)
      (toPayee : payee ∈ xs) (dest : miner ∈ xs) (charge : fee = tip + burn) :
    Change xs s i (hiddenFee (hiddenFee s payee amount amount 0) miner fee tip burn) j
  | document {s : State} {cs n miner fee tip burn}
      (dest : miner ∈ xs) (fits : fee ≤ nodeReserve) (charge : fee = tip + burn) :
    Change xs s ⟨cs,n+1⟩
      (hiddenFee s miner nodeReserve tip (burn + (nodeReserve - fee))) ⟨cs,n⟩
  | transfer {s : State} {payer who charge tip burn i} (src : payer ∈ xs) (dest : who ∈ xs)
      (funded : charge ≤ s.accounts payer) (exactFee : charge = tip + burn) :
    Change xs s i (publicDebit s payer who charge tip burn) i
  | discarded (s i) : Change xs s i s i

variable {xs : List Holder} {s t : State} {i j : Inventory}

theorem coveredParts (back : Balanced s i) {input change amount fee}
    (source : Exchange i input change j) (split : input = change + amount + fee) :
    s.pool.outgoing + amount ≤ s.pool.incoming ∧
    s.pool.outgoing + amount + fee ≤ s.pool.incoming ∧
    s.pool.incoming = s.pool.outgoing + amount + fee + total j := by
  have h := (exchanged source).2.2.2
  unfold Balanced at back
  omega

theorem eraseOne (safe : Safe xs s) (prior : Balanced s i) (c : Change xs s i t j) :
    Steps xs s t ∧ Balanced t j := by
  cases c with
  | ordinary a b h =>
    exact ⟨.more (.ordinary a b) (.done _),batchBalance safe prior a b h⟩
  | fund a b c =>
    refine ⟨.more (.deposit a b c) (.done _),?_⟩
    simp only [Balanced,privateDeposit,deposited] at prior ⊢
    omega
  | lock fresh ok room source split dest charge =>
    obtain ⟨first,second,rest⟩ := coveredParts prior source split
    exact ⟨.more (.lock fresh ok first room) (.more (.fee dest second charge) (.done _)),rest⟩
  | slot ok room inside d =>
    refine ⟨.more (.slot ok room inside d) (.done _),?_⟩
    simp only [Balanced,disburse,Escrow.post,(added _ _).2.2] at prior ⊢
    omega
  | payout source split payee dest charge =>
    obtain ⟨first,second,rest⟩ := coveredParts prior source split
    exact ⟨.more (.fee payee first rfl) (.more (.fee dest second charge) (.done _)),rest⟩
  | @document s cs n miner fee tip burn dest fits charge =>
    have v : total ⟨cs,n+1⟩ = total ⟨cs,n⟩ + nodeReserve := by
      have h := deposited ⟨cs,n⟩ 0 .dataV2
      simp only [deposit,cost] at h
      exact h
    unfold Balanced at prior
    rw [v] at prior
    have cover : s.pool.outgoing + nodeReserve ≤ s.pool.incoming := by omega
    have all : nodeReserve = tip + (burn + (nodeReserve - fee)) := by omega
    exact ⟨.more (.fee dest cover all) (.done _),
      show s.pool.incoming = s.pool.outgoing + nodeReserve + total ⟨cs,n⟩ by omega⟩
  | transfer a b c d => exact ⟨.more (.transfer a b c d) (.done _),prior⟩
  | discarded => exact ⟨.done _,prior⟩

inductive Path (xs : List Holder) : State → Inventory → State → Inventory → Prop
  | done (s i) : Path xs s i s i
  | more {s t u i j k} (now : Change xs s i t j) (later : Path xs t j u k) :
    Path xs s i u k

theorem eraseMany (safe : Safe xs s) (prior : Balanced s i) (h : Path xs s i t j) :
    Steps xs s t ∧ Balanced t j := by
  induction h with
  | done => exact ⟨.done _,prior⟩
  | more c _ ih =>
    have a := eraseOne safe prior c
    have b := ih ((sequenceCovered safe a.1).safe safe) a.2
    exact ⟨combineSteps a.1 b.1,b.2⟩

end Ghost.Stock

#print axioms Ghost.Stock.coveredParts
#print axioms Ghost.Stock.eraseOne
#print axioms Ghost.Stock.eraseMany
