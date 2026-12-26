import ValueRoutes
import ValueBlock

namespace Ghost.ValueFlow

open Ghost.Opening (Holder Terms Use Digest)
open Ghost.Escrow (Slot Action)

-- Each left side comes from the pinned Go calls. These equalities
-- include operand selection and order, even for coincident recipients.
theorem coinDeposit (o : Terms) (d : Digest) :
    nodeCoinIn o.sender o.value = ordinary o (.deposit .coinV2 d) := rfl

theorem dataDeposit (o : Terms) (d : Digest) :
    nodeDataIn o.sender = ordinary o (.deposit .dataV2 d) := rfl

theorem coinPayment (o : Terms) (u : Use) (kind : u.kind = .coinV2) :
    nodeCoinOut (Opening.destination u) o.miner u.packet.out u.packet.fee
      (Opening.tip u o.reference o.base) = payment o u := by
  simp only [payment,Opening.Use.debit,kind]
  rfl

theorem dataPayment (o : Terms) (u : Use) (kind : u.kind = .dataV2) :
    nodeDataOut o.miner (Opening.tip u o.reference o.base) = payment o u := by
  simp only [payment,Opening.Use.debit,kind]
  rfl

theorem policyOpen (s : Slot) : nodeOpen s.locked = lock s := rfl

theorem policyPay (s : Slot) (to : Holder) (n : Nat) : nodePay to n = slot s (.pay n) to n := rfl

theorem policyRecommit (s : Slot) (to : Holder) (n : Nat) :
    nodeRecommit n = slot s (.recommit n) to 0 := rfl

theorem policyClose (s : Slot) (to : Holder) :
    nodeClose s.remaining = slot s .close to 0 := rfl

theorem policyDebit (s : Slot) (miner : Holder) (a : Action) :
    nodeAction miner a.debit a.tip = slot s a.request miner a.tip := rfl

theorem policyCharge (miner : Holder) (fee tip : Nat) :
    nodePolicyFee miner fee tip = charge miner fee tip := rfl

theorem plainTransfer (payer to : Holder) (amount : Nat) :
    nodeTransfer payer to amount = send payer to amount amount := rfl

theorem gasPurchase (payer : Holder) (o : GasFees.Offer) :
    nodePurchase payer o = purchase payer o := rfl

theorem gasRefund (payer miner : Holder) (o : GasFees.Offer) (u : GasFees.Usage) :
    nodeRefund payer miner o u = refund payer miner o u := rfl

theorem subsidy (p : Emission.Profile) (h : Nat) (miner : Holder) :
    nodeReward p h miner = [.add miner (Emission.implementation p h)] := rfl

theorem gasOrder (payer miner : Holder) (o : GasFees.Offer) (u : GasFees.Usage) (ops : List Op) :
    nodePurchase payer o ++ ops ++ nodeRefund payer miner o u = metered payer miner o u ops := by
  rw [List.append_assoc,gasPurchase,gasRefund]
  rfl

theorem lastCredit (p : Emission.Profile) (h : Nat) (miner : Holder) (ops : List Op) :
    ops ++ nodeReward p h miner = finish p h miner ops := rfl

#print axioms coinDeposit
#print axioms dataDeposit
#print axioms coinPayment
#print axioms dataPayment
#print axioms policyOpen
#print axioms policyPay
#print axioms policyRecommit
#print axioms policyClose
#print axioms policyDebit
#print axioms policyCharge
#print axioms plainTransfer
#print axioms gasPurchase
#print axioms gasRefund
#print axioms subsidy
#print axioms gasOrder
#print axioms lastCredit

end Ghost.ValueFlow
