import BundleItem
import BindOrder

namespace Ghost.Grouped
open Opening
abbrev Row := List Nat
def raw (n : Nat) (xs : List Packet) := RootWire.serialize (RootWire.frame n (xs.map body))

variable {xs ys : List Packet} {n m : Nat}

theorem sizes (xs : List Packet) :
    (xs.map body).map List.length = List.replicate xs.length (RootWire.width .bundle) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.map_cons,width,ih,List.length_cons,List.replicate_succ]

theorem shape (pos : 0 < xs.length) (cap : xs.length ≤ Layers.capacity) :
    RootWire.validItems .bundle (xs.map body) := by
  rw [RootWire.validItems,List.length_map]
  exact ⟨pos,Nat.lt_of_le_of_lt cap (by decide),sizes xs⟩

theorem byteCount (pos : 0 < xs.length) (cap : xs.length ≤ Layers.capacity) (n : Nat) :
    (raw n xs).length = 11 + xs.length * 655 := by
  rw [raw,RootWire.lengthFrame (p := .bundle) (d := RootWire.frame n (xs.map body)) ⟨RootWire.headerLen _,shape pos cap⟩]
  simp only [RootWire.frame,List.length_map]
  rfl

theorem checkedFrame (pos : 0 < xs.length) (cap : xs.length ≤ Layers.capacity)
    {key : Row} (route : RootWire.pathGate .bundle key = true) (n : Nat) :
    RootWire.request .bundle key (raw n xs) = some (RootWire.frame n (xs.map body)) := by
  rw [RootWire.request,if_pos route]
  exact RootWire.decodeNode (shape pos cap) _

theorem unique (pos : 0 < xs.length) (cap : xs.length ≤ Layers.capacity)
    (pos' : 0 < ys.length) (cap' : ys.length ≤ Layers.capacity)
    (a : n < 2^64) (b : m < 2^64) (eq : raw n xs = raw m ys) :
    n = m ∧ xs.map body = ys.map body :=
  RootWire.allItems (shape pos cap) (shape pos' cap') a b eq

variable {F : Type}
abbrev Fold (F : Type) := Layers.Digest F → Row → Layers.Digest F

def header (o : Layers.Ops F) (n : Nat) : Layers.Binding F :=
  fun i => o.enc ((RootWire.head n)[i.val]?.getD 0)

def scope (o : Layers.Ops F) (r : Row) : Layers.Binding F :=
  fun i => o.enc (r[if i.val < 10 then i.val else 43]?.getD 0)

def link (o : Layers.Ops F) (K : Opening.Hash) (step : Fold F) : Layers.Input F Row :=
  ⟨step,scope o,checkedRow K⟩

structure Matches (o : Layers.Ops F) (K : Opening.Hash) (step : Fold F)
    (p : Layers.Child F Row) (n : Nat) (xs : List Packet) : Prop where
  proof : Layers.Shrink o (link o K step) p
  context : p.port.binding = header o n
  start : p.port.first = fun _ => o.enc 0
  count : p.port.count = o.enc xs.length
  finalPort : p.port.last = (xs.map body).foldl step p.port.first
  binding : Layers.binds (link o K step) p.port.first p.items (xs.map body)

variable {o : Layers.Ops F} {K : Opening.Hash} {step : Fold F} {p : Layers.Child F Row}

theorem certificate (bound : xs.length ≤ Layers.capacity) (h : Matches o K step p n xs) :
    p.items = xs.map body ∧ Layers.valid (link o K step) (header o n) (xs.map body) := by
  rw [← h.context]
  exact Layers.verifiedOrder o _ h.proof (by simpa using bound) (by simpa using h.count) h.finalPort h.binding

theorem eachPacket (bound : xs.length ≤ Layers.capacity) (h : Matches o K step p n xs)
    (x : Packet) (mem : x ∈ xs) :
    scope o (body x) = header o n ∧ ∃ u, realizes K x u := by
  have ok := (certificate bound h).2 (body x) (List.mem_map_of_mem mem)
  exact ⟨ok.1,rowConservation ok.2⟩

theorem atPosition (bound : xs.length ≤ Layers.capacity) (h : Matches o K step p n xs)
    (i : Nat) (hi : i < xs.length) :
    p.items[i]? = some (body xs[i]) ∧ scope o (body xs[i]) = header o n ∧
    ∃ u, realizes K xs[i] u := by
  refine ⟨?_,eachPacket bound h _ (List.getElem_mem hi)⟩
  rw [(certificate bound h).1,List.getElem?_map,List.getElem?_eq_getElem hi]
  rfl

end Ghost.Grouped

#print axioms Ghost.Grouped.sizes
#print axioms Ghost.Grouped.shape
#print axioms Ghost.Grouped.byteCount
#print axioms Ghost.Grouped.checkedFrame
#print axioms Ghost.Grouped.unique
#print axioms Ghost.Grouped.certificate
#print axioms Ghost.Grouped.eachPacket
#print axioms Ghost.Grouped.atPosition
