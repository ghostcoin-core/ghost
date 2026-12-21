import SignedOrder
import SignatureContent

namespace Ghost.Signed
open Layers

/-- Abstract signature and digest interfaces. The acceptance premise
    concerns the complete payload and the same public-key digest. -/
structure Checks (F : Type) where
  absorb : Digest F → Bytes → Digest F
  signature : Bytes → Bytes → Prop

variable {F : Type} (o : Ops F) (c : Checks F)

def slotOK (x : Content) := WellFormed x ∧ ∃ tr : Bytes,
  tr.length = 64 ∧ bounded tr ∧ fourLanes x.key tr ∧ c.signature tr (payload tr x.message)

def pipeline : Signatures F Content :=
  ⟨fun d x => c.absorb d (content x),slotOK c⟩

def authorized (x : Content) := WellFormed x ∧ ∃ tr : Bytes,
  tr.length = 64 ∧ x.key = tr.take 32 ∧
    c.signature tr (tr ++ ([0,11] ++ contextTag ++ x.message))

theorem authorizedSlot {x : Content} (ok : slotOK c x) : authorized c x := by
  obtain ⟨shape,tr,len,bytes,packed,checked⟩ := ok
  refine ⟨shape,tr,len,keyPrefix shape.keyBytes bytes shape.key len packed,?_⟩
  exact checked

theorem approved {p : Child F Content} {xs : List Content}
    (h : Wrapped o (pipeline c) p)
    (length : xs.length < 2^16)
    (n : p.port.count = o.enc xs.length)
    (last : p.port.last = xs.foldl (pipeline c).absorb p.port.first)
    (bound : binds (scope (pipeline c) p.port.binding) p.port.first p.items xs) :
    xs.length ≤ 7424 ∧ p.items = xs ∧ ∀ x ∈ xs, authorized c x := by
  obtain ⟨size,eq,ok⟩ := orderedWire o (pipeline c) h length n last bound
  exact ⟨size,eq,fun x hx => authorizedSlot c (ok x hx)⟩

end Ghost.Signed

#print axioms Ghost.Signed.authorizedSlot
#print axioms Ghost.Signed.approved
