import ChildLinks

namespace Ghost.Layers
variable {F R X : Type} (o : Ops F) (k : Input F R)

theorem onesOnly {cap n : Nat} (_le : n ≤ cap) [DecidableEq F] :
    (pack o cap n).count (o.enc 1) = n := by
  simp [pack,List.count_replicate,o.distinct]

theorem uniqueLength {cap n m : Nat} (le : n ≤ cap) (small : m ≤ cap)
    (eq : pack o cap n = pack o cap m) : n = m := by
  classical
  have counts := congrArg (List.count (o.enc 1)) eq
  rwa [onesOnly o le,onesOnly o small] at counts

/-- A certificate records the ordered items of the active prefix. Its
    count and digest come separately from the constrained public ports. -/
def Certificate (cap : Nat) (l : Binding F → Level F R X) (p : Child F R) :=
  ∃ slots m, m ≤ cap ∧ Ends o (l p.port.binding) p.port cap slots ∧
    slots.map Prod.fst = pack o cap m ∧ p.items = emit (l p.port.binding) (slots.take m)

theorem readBack {w cap : Nat} {l : Binding F → Level F R X}
    (impl : ∀ a, Implements o k a w (l a)) (fits : cap * w < characteristic)
    {p : Child F R} (h : Certificate o cap l p) :
    Covers o k (cap*w) p.port p.items := by
  obtain ⟨slots,m,le,run,shape,items⟩ := h
  obtain ⟨n,small,bits,covers⟩ := closed (impl _) fits run rfl
  have eq := uniqueLength o le small (shape.symm.trans bits)
  rw [items,eq]
  exact covers

def Batch := Certificate o batchSlots (leaf o k)
def Root := Certificate o rootSlots (fun a => nested o a (Batch o k))
def Shrink := Certificate o 1 (fun a => nested o a (Root o k))
def capacity := rootSlots * batchSlots

theorem dimensions : batchSlots = 8 ∧ rootSlots = 29 ∧ capacity = 232 ∧
    publicSize = bindingSize + digestSize + digestSize + 1 ∧ capacity < characteristic := by
  decide

theorem batch {p} (h : Batch o k p) : Covers o k batchSlots p.port p.items :=
  readBack o k (leafOK o k) (by decide) h

theorem root {p} (h : Root o k p) : Covers o k capacity p.port p.items :=
  readBack o k (fun _ => nestOK o k (fun _ => batch o k)) (by decide) h

theorem shrink {p} (h : Shrink o k p) : Covers o k capacity p.port p.items :=
  readBack o k (fun _ => nestOK o k (fun _ => root o k)) (by decide) h

theorem agreesWithNode {p} {actual : List R}
    (h : Shrink o k p) (len : actual.length ≤ capacity)
    (n : p.port.count = o.enc actual.length)
    (d : p.port.last = actual.foldl k.absorb p.port.first) :
    p.items.length = actual.length ∧
    p.items.foldl k.absorb p.port.first = actual.foldl k.absorb p.port.first ∧
    valid k p.port.binding p.items := by
  obtain ⟨good,bound,reaches,total⟩ := shrink o k h
  have cap : capacity < characteristic := by decide
  exact ⟨o.inj _ _ (by omega) (by omega) (total.symm.trans n),reaches.trans d,good⟩

end Ghost.Layers

#print axioms Ghost.Layers.onesOnly
#print axioms Ghost.Layers.uniqueLength
#print axioms Ghost.Layers.readBack
#print axioms Ghost.Layers.dimensions
#print axioms Ghost.Layers.batch
#print axioms Ghost.Layers.root
#print axioms Ghost.Layers.shrink
#print axioms Ghost.Layers.agreesWithNode
