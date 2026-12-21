import SignatureLayers
import BindOrder

namespace Ghost.Signed
open Layers

variable {F R : Type} (o : Ops F) (v : Signatures F R)

theorem exactCount {p} {xs : List R} (proof : Wrapped o v p)
    (size : xs.length ≤ limit) (same : p.port.count = o.enc xs.length) :
    p.items.length = xs.length := by
  obtain ⟨_,len,_,num⟩ := wrapped o v proof
  have bound : limit < characteristic := by decide
  exact o.inj _ _ (by omega) (by omega) (num.symm.trans same)

theorem order {p} {xs : List R} (proof : Wrapped o v p)
    (size : xs.length ≤ limit) (same : p.port.count = o.enc xs.length)
    (digest : p.port.last = xs.foldl v.absorb p.port.first)
    (binding : binds (scope v p.port.binding) p.port.first p.items xs) :
    p.items = xs ∧ ∀ x ∈ xs, v.verified x := by
  obtain ⟨good,_,last,_⟩ := wrapped o v proof
  have eq := sameOrder _ binding (exactCount o v proof size same) (last.trans digest)
  rw [←eq]
  exact ⟨rfl,fun x hx => (good x hx).2⟩

theorem activeAt {p} {xs : List R} (proof : Wrapped o v p)
    (size : xs.length ≤ limit) (same : p.port.count = o.enc xs.length)
    (digest : p.port.last = xs.foldl v.absorb p.port.first)
    (binding : binds (scope v p.port.binding) p.port.first p.items xs)
    (i : Nat) (lt : i < xs.length) :
    p.items[i]? = some xs[i] ∧ v.verified xs[i] := by
  obtain ⟨items,ok⟩ := order o v proof size same digest binding
  exact ⟨by rw [items,List.getElem?_eq_getElem lt],ok _ (List.getElem_mem lt)⟩

theorem countBound {p} (proof : Wrapped o v p) {n : Nat}
    (small : n < characteristic) (same : p.port.count = o.enc n) : n ≤ limit := by
  obtain ⟨_,le,_,num⟩ := wrapped o v proof
  have bound : limit < characteristic := by decide
  rwa [o.inj n p.items.length small (by omega) (same.symm.trans num)]

theorem orderedWire {p} {xs : List R} (proof : Wrapped o v p)
    (size : xs.length < 2^16) (same : p.port.count = o.enc xs.length)
    (digest : p.port.last = xs.foldl v.absorb p.port.first)
    (binding : binds (scope v p.port.binding) p.port.first p.items xs) :
    xs.length ≤ limit ∧ p.items = xs ∧ ∀ x ∈ xs, v.verified x := by
  have small : xs.length < characteristic := Nat.lt_trans size (by decide)
  have bound := countBound o v proof small same
  exact ⟨bound,order o v proof bound same digest binding⟩

theorem maskSchedule : masks = (List.range (chunkSlots+1)).map
    (fun n => (n,(2^n-1)*2^(chunkSlots-n),7*chunkSlots-3)) := by decide +kernel

end Ghost.Signed

#print axioms Ghost.Signed.exactCount
#print axioms Ghost.Signed.order
#print axioms Ghost.Signed.activeAt
#print axioms Ghost.Signed.countBound
#print axioms Ghost.Signed.orderedWire
#print axioms Ghost.Signed.maskSchedule
