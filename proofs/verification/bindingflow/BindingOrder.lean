import SettlementAdmission
import IntrinsicAuth
import PaymentExecution

namespace Ghost.BindingFlow

open Ghost.Opening (Holder)
open Ghost.Registry (Payment Authorized Root)
open Ghost.BlockSettlement (Transfer cost)
open Ghost.GasFees (Offer)

-- Plain value transfers only. The digest function observes the chain
-- context and these exact fields. Remaining message fields are empty.
structure Order where
  network : Nat
  payer : Holder
  recipient : Holder
  nonce : Nat
  limit : Nat
  cap : Nat
  priority : Nat
  amount : Nat
  declared : Nat
  deriving DecidableEq

structure Row where
  order : Order
  key : Nat
  carriedHash : Nat
  storedKey : Nat
  storedScheme : Nat
  deriving DecidableEq

abbrev Hash := Order → Nat

def payment (digest : Hash) (r : Row) : Payment :=
  ⟨⟨r.order.payer.toNat,r.key,r.carriedHash⟩,
    digest r.order,r.storedKey,r.storedScheme,r.order.declared⟩

def offer (base : Nat) (x : Order) : Offer :=
  ⟨x.limit,x.cap,x.priority,base,x.amount⟩

def intrinsic (scheme : Nat) : Option Nat := do
  let extra ← Intrinsic.extra .binding scheme
  Intrinsic.projected .call ⟨0,0,0,0⟩ extra

def charge (r : Row) := (intrinsic r.order.declared).getD 0

-- This profile has neither a code execution charge nor a refund counter.
-- The message is only run after a recognized scheme and sufficient gas.
def transfer (base : Nat) (r : Row) : Transfer :=
  ⟨r.order.payer,r.order.recipient,offer base r.order,
    ⟨r.order.limit - charge r,0⟩,.success⟩

theorem tariff : intrinsic 1 = some 42024 ∧ intrinsic 3 = some 42536 := by decide

variable {r : Row} {digest : Hash} {rescue : Bool}

theorem identity (ok : Authorized rescue (payment digest r)) :
    r.key = r.storedKey ∧ r.storedKey ≠ 0 ∧ r.carriedHash = digest r.order ∧
    r.order.declared = r.storedScheme := by
  have binding := ok.1
  have eq := Registry.nodeEq.mp binding
  exact ⟨eq.1.symm,ok.2.1,eq.2,ok.2.2.1⟩

theorem chargeCases (ok : Authorized rescue (payment digest r)) :
    (r.order.declared = 1 ∧ charge r = 42024) ∨
    (rescue = true ∧ r.order.declared = 3 ∧ charge r = 42536) := by
  have same := (identity ok).2.2.2
  rcases ok.2.2.2 with h | ⟨h,live⟩
  · have one : r.order.declared = 1 := same.trans h
    exact .inl ⟨one,by rw [charge,one,tariff.1]; rfl⟩
  · have three : r.order.declared = 3 := same.trans h
    exact .inr ⟨live,three,by rw [charge,three,tariff.2]; rfl⟩

theorem exactCharge (base : Nat) (available : charge r ≤ r.order.limit) :
    cost (transfer base r) = charge r := by
  simp only [cost,transfer,GasFees.charged,GasFees.remaining,GasFees.refundExact,
    Nat.zero_min,Nat.add_zero,GasFees.gasUsed,offer]
  exact Nat.sub_sub_self available

theorem chargeBounds (base : Nat) (ok : Authorized rescue (payment digest r))
    (available : charge r ≤ r.order.limit) :
    42024 ≤ cost (transfer base r) ∧ cost (transfer base r) ≤ 42536 := by
  rw [exactCharge base available]
  rcases chargeCases ok with ⟨_,h⟩ | ⟨_,_,h⟩ <;> omega

#print axioms tariff
#print axioms identity
#print axioms chargeCases
#print axioms exactCharge
#print axioms chargeBounds

end Ghost.BindingFlow
