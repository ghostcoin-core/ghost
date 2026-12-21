import PaymentWire

namespace Ghost.PaymentBridge
open Layers

variable {F : Type} (o : Ops F)

def header (n : Nat) : Binding F :=
  fun i => o.enc (Signed.atByte (RootWire.head n) i.val)

theorem version (n : Nat) :
    header o n ⟨8,by decide⟩ = o.enc 0 ∧ header o n ⟨9,by decide⟩ = o.enc 2 ∧
    header o n ⟨10,by decide⟩ = o.enc 2 := by
  exact ⟨rfl,rfl,rfl⟩

theorem atIndex (n i : Nat) (hi : i < 8) :
    header o n ⟨i,by unfold bindingSize; omega⟩ = o.enc (Opening.digit n 8 i) := by
  have size : i < (RootWire.idBytes n).length := by simpa [RootWire.idBytes]
  simp only [header, Signed.atByte, RootWire.head, List.getElem?_append_left size]
  simp only [RootWire.idBytes, List.getElem?_ofFn, dif_pos hi, Option.getD_some]

theorem tagExact {n m : Nat} (a : n < 2^64) (b : m < 2^64)
    (same : header o n = header o m) : n = m := by
  apply exactWord (n := 8) a b
  unfold word
  apply congrArg List.ofFn
  funext i
  have lo (k : Nat) : Opening.digit k 8 i.val < characteristic :=
    Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 256)) (by decide)
  apply o.inj _ _ (lo n) (lo m)
  rw [← atIndex o n i.val i.isLt, ← atIndex o m i.val i.isLt, same]

theorem startWidth : bindingSize = RootWire.bindingBytes ∧ digestSize = 9 ∧
    publicSize = bindingSize + 2 * digestSize + 1 := by decide

end Ghost.PaymentBridge

#print axioms Ghost.PaymentBridge.version
#print axioms Ghost.PaymentBridge.atIndex
#print axioms Ghost.PaymentBridge.tagExact
#print axioms Ghost.PaymentBridge.startWidth
