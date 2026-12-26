import ValueOrdinary

namespace Ghost.ValueFlow

open Ghost.Opening (Holder Wallets credit)
open Ghost.Supply
open Ghost.TotalWords (words)

def lock (entry : Escrow.Slot) := counters (TotalWords.opening entry.locked)

def disbursement (r : Escrow.Request) (who : Holder) (amount : Nat) : List Op :=
  match r with
  | .pay _ | .debit .. => [.add who amount]
  | .close | .recommit _ => []

def slot (entry : Escrow.Slot) (r : Escrow.Request) (who : Holder) (amount : Nat) :=
  counters (TotalWords.request entry r) ++ disbursement r who amount

def charge (who : Holder) (total tip : Nat) : List Op :=
  [.post (.release (words total)), .add who tip]

def send (payer who : Holder) (total tip : Nat) : List Op :=
  [.sub payer total, .add who tip]

variable {xs : List Holder} {s : State} {who payer : Holder} {total tip burn : Nat}

theorem openingPost (safe : Safe xs s) {entry : Escrow.Slot}
    (cover : s.pool.outgoing + entry.locked ≤ s.pool.incoming)
    (room : s.pool.held + entry.locked < 2^256) :
    inspect (view s) (lock entry) = some ⟨s.accounts,Escrow.enter s.pool entry⟩ :=
  written _ (TotalWords.locked s.pool entry cover safe.backed.fits.1 room)

theorem distribution {w : Wallets} {entry r amount fee}
    (b : Escrow.Book) (allocation : Distribute entry r amount fee)
    (enough : credit w who amount who < 2^256) :
    inspect ⟨w,b⟩ (disbursement r who amount) = some ⟨credit w who amount,b⟩ := by
  cases allocation with
  | pay => exact plus _ (plusLimit enough)
  | act => exact plus _ (plusLimit enough)
  | close | replace => rw [plusZero]; rfl

theorem slotPost {pre suf : Escrow.Slots} {b : Escrow.Book} {key entry r amount fee lost wallets}
    (start : Safe xs ⟨wallets,b,pre ++ ⟨key,entry⟩ :: suf,lost⟩)
    (ok : Escrow.enabled entry r) (room : b.incoming + r.returned < 2^256)
    (inside : who ∈ xs) (pay : Distribute entry r amount fee) :
    inspect ⟨wallets,b⟩ (slot entry r who amount) =
      some ⟨credit wallets who amount,Escrow.post b entry r⟩ := by
  have afterPay := (fromSlot start ok room inside pay).safe start
  have enough := Escrow.reserveSufficient start.backed ok
  exact sequence (written _ (TotalWords.posted b entry r enough start.backed.fits.2.2 room))
    (distribution _ pay (accountWord afterPay inside))

theorem feePost (safe : Safe xs s) (dest : who ∈ xs)
    (cover : s.pool.outgoing + total ≤ s.pool.incoming) (charged : total = tip + burn) :
    inspect (view s) (charge who total tip) =
      some (view (hiddenFee s who total tip burn)) := by
  have next := (policyCharge safe dest cover charged).safe safe
  have room := Nat.lt_of_le_of_lt cover safe.backed.fits.1
  have small : credit s.accounts who tip who < 2^256 := accountWord next dest
  exact sequence (outgoing _ room) (plus _ (plusLimit small))

theorem sendPost (safe : Safe xs s) (src : payer ∈ xs) (dest : who ∈ xs)
    (enough : total ≤ s.accounts payer) (charged : total = tip + burn) :
    inspect (view s) (send payer who total tip) =
      some (view (publicDebit s payer who total tip burn)) := by
  have next := (publicCharge safe src dest enough charged).safe safe
  have small : credit (Opening.debit s.accounts payer total) who tip who < 2^256 :=
    accountWord next dest
  exact sequence (minus _ enough (accountWord safe src)) (plus _ (plusLimit small))

theorem selfPost (safe : Safe xs s) (src : payer ∈ xs)
    (enough : total ≤ s.accounts payer) (charged : total = tip + burn) :
    ∃ b, inspect (view s) (send payer payer total tip) = some b ∧
      b.balances payer + burn = s.accounts payer ∧ b.pool = s.pool := by
  refine ⟨_,sendPost safe src src enough charged,?_,rfl⟩
  simp [view,publicDebit,credit,Opening.debit,Opening.updated]
  omega

#print axioms openingPost
#print axioms distribution
#print axioms slotPost
#print axioms feePost
#print axioms sendPost
#print axioms selfPost

end Ghost.ValueFlow
