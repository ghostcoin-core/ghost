import PaymentTag

namespace Ghost.PaymentBridge
open Layers

variable {F : Type} (o : Ops F) (c : Signed.Checks F)

def zero : Digest F := fun _ => o.enc 0

def endState (xs : Rows) :=
  xs.foldl (fun d b => c.absorb d (row b)) (zero o)

def claim (n : Nat) (xs : Rows) : Public F :=
  ⟨header o n,zero o,endState o c xs,o.enc xs.length⟩

theorem foldRows (xs : Rows) (d : Digest F) :
    (xs.map encode).foldl (Signed.pipeline c).absorb d =
      xs.foldl (fun z b => c.absorb z (row b)) d := by
  induction xs generalizing d with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih]
    rfl

def ofFrame (d : RootWire.FrameData) : Public F :=
  ⟨fun i => o.enc (Signed.atByte d.header i.val),zero o,
    d.items.foldl c.absorb (zero o), o.enc d.items.length⟩

theorem foldEncoded (xs : Rows) (d : Digest F) :
    (xs.map row).foldl c.absorb d = xs.foldl (fun z b => c.absorb z (row b)) d := by
  induction xs generalizing d with
  | nil => rfl
  | cons b bs ih => rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih]

def decode (key raw : List Nat) :=
  (RootWire.request .payment key raw).map (ofFrame o c)

variable {key : List Nat} {n : Nat} {xs : Rows} {p : Child F Signed.Content}

theorem samePublics (h : legal xs) (gate : RootWire.pathGate .payment key = true) :
    decode o c key (raw n xs) = some (claim o c n xs) := by
  rw [decode,parseFrame h gate,Option.map_some]
  simp only [ofFrame,RootWire.frame,foldEncoded,List.length_map]
  rfl

-- Proof soundness for the selected verifier, and binding on the two
-- compared digest traces. There is no premise about the equality of
-- payment lists or the authorization of any particular payment.
structure ProofAt (key : List Nat) (n : Nat) (xs : Rows) (p : Child F Signed.Content) : Prop where
  checked : decode o c key (raw n xs) = some p.port
  index : p.index = o.enc 0
  proof : Signed.Wrapped o (Signed.pipeline c) p
  binding : binds (Signed.scope (Signed.pipeline c) p.port.binding)
    p.port.first p.items (xs.map encode)

variable {o c}

theorem selected (h : ProofAt o c key n xs p) : RootWire.pathGate .payment key = true := by
  have checked := h.checked
  unfold decode RootWire.request at checked
  split at checked
  · assumption
  · contradiction

theorem portEq (good : legal xs) (h : ProofAt o c key n xs p) :
    p.port = claim o c n xs :=
  Option.some.inj (h.checked.symm.trans (samePublics o c good (selected h)))

theorem rootIdentity (good : legal xs) (h : ProofAt o c key n xs p) :
    p.index = o.enc 0 ∧ p.port.binding = header o n ∧
    p.port.first = zero o ∧ p.port.count = o.enc xs.length := by
  rw [portEq good h]
  exact ⟨h.index,rfl,rfl,rfl⟩

theorem noOtherNetwork {key' m ys} (a : legal xs) (b : legal ys)
    (u : n < 2^64) (v : m < 2^64)
    (h : ProofAt o c key n xs p) (j : ProofAt o c key' m ys p) : n = m :=
  tagExact o u v ((rootIdentity a h).2.1.symm.trans (rootIdentity b j).2.1)

theorem ordered (good : legal xs) (h : ProofAt o c key n xs p) :
    xs.length ≤ 7424 ∧ p.items = xs.map encode ∧ ∀ x ∈ xs, Signed.authorized c (encode x) := by
  have size : (xs.map encode).length < 2^16 := by
    rw [List.length_map]
    exact Nat.lt_succ_of_le good.2
  have count : p.port.count = o.enc (xs.map encode).length := by
    rw [List.length_map]; exact (rootIdentity good h).2.2.2
  have last : p.port.last = (xs.map encode).foldl (Signed.pipeline c).absorb p.port.first := by
    rw [portEq good h,foldRows]
    rfl
  obtain ⟨bound,eq,all⟩ := Signed.approved o c h.proof size count last h.binding
  rw [List.length_map] at bound
  exact ⟨bound,eq,fun x mem => all _ (List.mem_map_of_mem mem)⟩

theorem sameWitness {key' m ys} (a : legal xs) (b : legal ys)
    (sx : canonical xs) (sy : canonical ys)
    (h : ProofAt o c key n xs p) (j : ProofAt o c key' m ys p) : xs = ys := by
  have eq := (ordered a h).2.1.symm.trans (ordered b j).2.1
  apply exactList sx sy
  simpa only [List.map_map,Function.comp_def,row] using congrArg (List.map Signed.content) eq

end Ghost.PaymentBridge

#print axioms Ghost.PaymentBridge.foldRows
#print axioms Ghost.PaymentBridge.foldEncoded
#print axioms Ghost.PaymentBridge.samePublics
#print axioms Ghost.PaymentBridge.selected
#print axioms Ghost.PaymentBridge.portEq
#print axioms Ghost.PaymentBridge.rootIdentity
#print axioms Ghost.PaymentBridge.noOtherNetwork
#print axioms Ghost.PaymentBridge.ordered
#print axioms Ghost.PaymentBridge.sameWitness
