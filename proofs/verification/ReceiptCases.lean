import ReceiptEncoding
import BoundCases

namespace Ghost.Opening
namespace Samples

def paymentLog : Fin 5 → ReceiptBytes
  | 0 => claimCaseReceipt
  | 1 => partCaseReceipt
  | 2 => fullCaseReceipt
  | 3 => claimChangeReceipt
  | _ => partChangeReceipt

def decisionLog (b : Bool) := if b then releaseCaseReceipt else revokeCaseReceipt

def startAt (i : Fin 5) : Location := ⟨0,if i.val < 3 then 1 else 2⟩

def unpacked (n k : Nat) := List.ofFn (fun i : Fin k => (Sample.byteAt n i.val).val)

def bytesMatch (u : Use) (p : Location) (observed : ReceiptBytes) (width : Nat) :=
  let b : Bloom := fun i => Sample.byteAt observed.bloom i.val
  let a : Digest := Sample.packed observed.topic
  serialized u p b a = unpacked observed.raw width ∧
  singleInput u p b a = unpacked observed.input (width+9)

set_option maxRecDepth 8192 in
theorem decisionMatches : ∀ b, bytesMatch (act b) ⟨0,0⟩ (decisionLog b) 384 := by
  unfold bytesMatch
  decide +kernel

set_option maxRecDepth 8192 in
theorem paymentMatches : ∀ i, bytesMatch (pay i) (startAt i) (paymentLog i) 839 := by
  unfold bytesMatch
  decide +kernel

theorem distinctReceipts :
    (decisionLog true).root ≠ (decisionLog false).root ∧
    (paymentLog 0).root ≠ (paymentLog 2).root ∧
    (paymentLog 0).root ≠ (paymentLog 1).root ∧
    (paymentLog 1).root ≠ (paymentLog 2).root := by decide +kernel

end Samples

end Ghost.Opening
#print axioms Ghost.Opening.Samples.paymentMatches
#print axioms Ghost.Opening.Samples.decisionMatches
#print axioms Ghost.Opening.Samples.distinctReceipts
