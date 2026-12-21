import Settled

namespace Ghost.Opening
open Journal

structure Backed (m : Money) (xs : List Holder) (retired : Nat) : Prop where
  uniq : xs.Nodup
  valid : (m.book xs retired).valid
  small : (m.book xs retired).stock < 2^256

-- Accurate preconditions for the retained phases. The sender can fund
-- a commit and the incoming counter must accept its increment. A reveal
-- has passed the fee rule and its debit fits in the hidden pool.
structure CanLock (m : Money) (xs : List Holder) (o : Terms) (k : Kind) : Prop where
  owner : o.sender ∈ xs
  funded : o.locked k ≤ m.accounts o.sender
  room : m.incoming + o.locked k < 2^256

structure CanPay (m : Money) (xs : List Holder) (o : Terms) (u : Use) : Prop where
  recipient : destination u ∈ xs
  beneficiary : o.miner ∈ xs
  fees : FeeAccepted u o.reference o.base
  covered : u.debit ≤ m.incoming - m.outgoing

theorem depositSafe {m xs r o k} (h : Backed m xs r) (ok : CanLock m xs o k)
    (d : Digest) :
    settle o (.deposit k d) m (Request.program (.deposit k d)) = m.locked o k ∧
    (m.book xs r).lock (o.locked k) = some ((m.locked o k).book xs r) := by
  have owns := amountWithin h.uniq ok.owner m.accounts
  have all := h.small
  simp only [Book.stock,Book.held,Money.book] at all
  have empty := ok.funded
  have room := ok.room
  have paid := sumDebit h.uniq ok.owner m.accounts ok.funded
  refine ⟨depositExact o m k d room (by omega),?_⟩
  have cash : totalOf m.accounts xs - o.locked k =
      totalOf (debit m.accounts o.sender (o.locked k)) xs := by omega
  simp only [Money.book,Money.locked,Book.lock,if_pos (And.intro
    (show o.locked k ≤ totalOf m.accounts xs by omega) room),cash]

theorem settlementRange {m xs r o K u} (h : Backed m xs r) (ok : CanPay m xs o u)
    (proof : Verified K u) :
    m.outgoing + u.debit < 2^256 ∧
    m.accounts (destination u) + u.packet.out < 2^256 ∧
    credit m.accounts (destination u) u.packet.out o.miner +
      tip u o.reference o.base < 2^256 := by
  have valid := h.valid
  have all := h.small
  simp only [Book.stock,Book.held,Book.valid,Money.book] at valid all
  have cap := ok.covered
  have alloc := (feeSplit proof ok.fees).2.1
  have payee := amountWithin h.uniq ok.recipient m.accounts
  have producer := amountWithin h.uniq ok.beneficiary
    (credit m.accounts (destination u) u.packet.out)
  rw [sumCredit h.uniq ok.recipient] at producer
  omega

def Terms.removed (o : Terms) (u : Use) := burn u o.reference o.base + u.forfeit

theorem paidBook {m xs r o K u} (h : Backed m xs r) (ok : CanPay m xs o u)
    (proof : Verified K u) :
    (m.book xs r).pay u o.reference o.base =
    some ((m.paid o u).book xs (r + o.removed u)) := by
  have cap := ok.covered
  have space := (settlementRange h ok proof).1
  simp only [Book.pay,Book.held,Money.book,Money.paid,if_pos (And.intro cap space),
    sumCredit h.uniq ok.beneficiary,sumCredit h.uniq ok.recipient,
    Terms.removed,Nat.add_assoc]

theorem paymentSafe {m xs r o K u} (h : Backed m xs r) (ok : CanPay m xs o u)
    (proof : Verified K u) :
    settle o (.spend u) m (Request.program (.spend u)) = m.paid o u ∧
    Backed (m.paid o u) xs (r + o.removed u) ∧
    ((m.paid o u).book xs (r + o.removed u)).stock = (m.book xs r).stock := by
  have cap := settlementRange h ok proof
  have done := payBalance h.valid proof ok.fees (paidBook h ok proof)
  exact ⟨spendExact proof o m cap.1 cap.2.1 cap.2.2,
    ⟨h.uniq,done.1,done.2.1.symm ▸ h.small⟩,done.2.1⟩

end Ghost.Opening
#print axioms Ghost.Opening.depositSafe
#print axioms Ghost.Opening.settlementRange
#print axioms Ghost.Opening.paidBook
#print axioms Ghost.Opening.paymentSafe
