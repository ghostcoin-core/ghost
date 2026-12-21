import OrderedBatches
import SignatureLayout

namespace Ghost.Signed
open Layers

/-- A signature slot contributes content to a digest. In contrast with
    ordinary reveal children, it has no per-slot layer binding. -/
structure Signatures (F R : Type) where
  absorb : Digest F → R → Digest F
  verified : R → Prop

variable {F R X : Type} (o : Ops F) (v : Signatures F R)

/-- The binding is inherited from the layer. No claim that the
    signature alone establishes the layer's network is made. -/
def scope (a : Binding F) : Input F R := ⟨v.absorb,fun _ => a,v.verified⟩

def item : Level F R R where
  part x := [x]
  weight _ := o.enc 1
  next := v.absorb
  check _ _ _ x := v.verified x

theorem slot (a : Binding F) : Implements o (scope v a) a 1 (item o v) := by
  intro i d x ok
  refine ⟨?_, Nat.le_refl 1,rfl,rfl⟩
  intro r mem
  have eq : r = x := by simpa [item] using mem
  exact ⟨rfl,eq.symm ▸ ok⟩

def Summary (width : Nat) (p : Child F R) :=
  Covers o (scope v p.port.binding) width p.port p.items

theorem liftChild {width} {child : Child F R → Prop}
    (covered : ∀ p, child p → Summary o v width p) (a : Binding F) :
    Implements o (scope v a) a width (nested o a child) := by
  intro i d x ok
  have eq := (indexAndStart o ok).2
  obtain ⟨_,done,_⟩ := ok
  obtain ⟨good,len,last,num⟩ := covered x done
  rw [eq] at last
  exact ⟨fun r mem => ⟨rfl,(good r mem).2⟩,len,num,last.symm⟩

theorem compose {unit slots : Nat} {l : Binding F → Level F R X}
    (impl : ∀ a, Implements o (scope v a) a unit (l a))
    (fits : slots * unit < characteristic)
    {p : Child F R} (h : Certificate o slots l p) : Summary o v (slots * unit) p := by
  obtain ⟨s,m,le,run,bits,items⟩ := h
  obtain ⟨n,small,mask,bound⟩ := closed (impl _) fits run rfl
  have eq := uniqueLength o le small (bits.symm.trans mask)
  unfold Summary
  rw [items,eq]
  exact bound

def Chunk := Certificate o chunkSlots (fun _ => item o v)
def Group := Certificate o chunks (fun a => nested o a (Chunk o v))
def Collection := Certificate o batches (fun a => nested o a (Group o v))
def Wrapped := Certificate o 1 (fun a => nested o a (Collection o v))
def limit := batches * (chunks * chunkSlots)

theorem plan :
    chunkSlots = 32 ∧ chunks = batchSlots ∧ batches = rootSlots ∧
    chunks * chunkSlots = 256 ∧ limit = 7424 ∧ limit < characteristic := by decide

theorem chunk {x} (h : Chunk o v x) : Summary o v chunkSlots x :=
  compose o v (slot o v) (by decide) h

theorem group {x} (h : Group o v x) : Summary o v (chunks * chunkSlots) x :=
  compose o v (liftChild o v (fun _ => chunk o v)) (by decide) h

theorem collection {x} (h : Collection o v x) : Summary o v limit x :=
  compose o v (liftChild o v (fun _ => group o v)) (by decide) h

theorem wrapped {x} (h : Wrapped o v x) : Summary o v limit x :=
  compose o v (liftChild o v (fun _ => collection o v)) (by decide) h

end Ghost.Signed

#print axioms Ghost.Signed.slot
#print axioms Ghost.Signed.liftChild
#print axioms Ghost.Signed.compose
#print axioms Ghost.Signed.plan
#print axioms Ghost.Signed.chunk
#print axioms Ghost.Signed.group
#print axioms Ghost.Signed.collection
#print axioms Ghost.Signed.wrapped
