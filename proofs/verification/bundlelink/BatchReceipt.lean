import BundleFees

namespace Ghost.Grouped
open Bundle

inductive Pairs (K : Opening.Hash) : List Opening.Packet → List Opening.Use → Prop
  | empty : Pairs K [] []
  | next {x xs u us} : realizes K x u → Pairs K xs us → Pairs K (x :: xs) (u :: us)

def inputs (us : List Opening.Use) := (us.map fun u => u.input.value).sum
def change (us : List Opening.Use) := (us.map fun u => u.successor.value).sum

variable {K : Opening.Hash} {xs : List Opening.Packet} {us : List Opening.Use}

theorem assemble (h : ∀ x ∈ xs, ∃ u, realizes K x u) : ∃ us, Pairs K xs us := by
  induction xs with
  | nil => exact ⟨[],.empty⟩
  | cons x xs ih =>
    obtain ⟨u,ok⟩ := h x List.mem_cons_self
    obtain ⟨us,rest⟩ := ih fun y mem => h y (List.mem_cons_of_mem _ mem)
    exact ⟨_,.next ok rest⟩

theorem paired (h : Pairs K xs us) :
    us.length = xs.length ∧ us.map (fun u => body u.packet) = xs.map body := by
  induction h with
  | empty => exact ⟨rfl,rfl⟩
  | next first _ ih =>
    simp only [List.map_cons,List.length_cons,first.2.1,ih.1,ih.2,and_self]

theorem balance (h : Pairs K xs us) :
    inputs us = sumField Opening.Packet.out xs + change us + sumField Opening.Packet.fee xs := by
  induction h with
  | empty => rfl
  | next first _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,val⟩ := first
    simp only [inputs,change,sumField,List.map_cons,List.sum_cons] at ih ⊢
    omega

variable {F σ : Type} {o : Layers.Ops F} {step : Fold F} {p : Layers.Child F Row}
    {n beta : Nat} {checked : Bool} {c d : Candidate σ} {ds : List (Prepared σ)}

structure Packed (o : Layers.Ops F) (K : Opening.Hash) (step : Fold F)
    (p : Layers.Child F Row) (n beta : Nat) (checked : Bool) (c d : Candidate σ)
    (ds : List (Prepared σ)) : Prop where
  limit : c.room + c.used ≤ blockLimit
  pack : tryPack c checked beta (ds.map Prepared.result) = some d
  verified : checked = true → Matches o K step p n (ds.map Prepared.packet)
  quotes : ∃ refs height, quoted refs height beta ds

variable (h : Packed o K step p n beta checked c d ds)
include h

theorem bounds : 0 < ds.length ∧ ds.length ≤ 31 ∧ ds.length ≤ Layers.capacity := by
  have nz := nonEmptyCount h.pack
  have cap := (exactGas h.pack h.limit).2.2.2.1
  rw [List.length_map] at nz cap
  exact ⟨nz,cap,Nat.le_trans cap (by decide)⟩

theorem ports : Matches o K step p n (ds.map Prepared.packet) :=
  h.verified (acceptedState h.pack).1

theorem inOrder : p.items = (ds.map Prepared.packet).map body ∧
    p.items.length = ds.length ∧ (raw n (ds.map Prepared.packet)).length = 11 + ds.length * 655 := by
  obtain ⟨pos,_,cap⟩ := bounds h
  have size : (ds.map Prepared.packet).length ≤ Layers.capacity := by rwa [List.length_map]
  have eq := (certificate size (ports h)).1
  refine ⟨eq,by rw [eq,List.length_map,List.length_map],?_⟩
  rw [byteCount (by rwa [List.length_map]) size,List.length_map]

theorem atIndex (i : Nat) (hi : i < ds.length) :
    p.items[i]? = some (body ds[i].packet) ∧ onNetwork n ds[i].packet ∧
    ∃ u, realizes K ds[i].packet u := by
  have size : (ds.map Prepared.packet).length ≤ Layers.capacity := by
    rw [List.length_map]
    exact (bounds h).2.2
  obtain ⟨index,net,val⟩ := atPosition size (ports h) i (by rwa [List.length_map])
  simp only [List.getElem_map] at index net val
  exact ⟨index,matchesHeader net,val⟩

theorem certifiedEffects : ∃ us, Pairs K (effects ds) us := by
  apply assemble
  intro x mem
  exact (eachPacket (by rw [List.length_map]; exact (bounds h).2.2) (ports h)
    x ((subsequence ds).subset mem)).2

theorem receipt :
    let items := ds.map Prepared.result
    let ps := payments items
    ∃ us, Pairs K (effects ds) us ∧ 0 < us.length ∧ us.length + skips items = ds.length ∧
      inputs us = sumField Opening.Packet.out (effects ds) + change us + burned beta ps + tips beta ps ∧
      beta * (d.used - c.used) ≤ burned beta ps ∧ d.used = c.used + reserve ds.length ∧
      d.state = retained c.state ps ∧ decideBundle false beta c.state items = .keep d.state := by
  obtain ⟨refs,height,rates⟩ := h.quotes
  obtain ⟨us,pairedRows⟩ := certifiedEffects h
  obtain ⟨state,splits,coverage,pos⟩ := committedReceipt h.pack (prices rates)
  obtain ⟨_,_,keep,_,gas⟩ := acceptedState h.pack
  have counted := (acceptedCoverage keep (prices rates)).2.1
  rw [List.length_map] at counted gas
  have len := (paired pairedRows).1.trans (count ds)
  refine ⟨us,pairedRows,by rwa [len],by rwa [len],?_,coverage,gas,state,replayOfPacked keep⟩
  dsimp only
  rw [balance pairedRows,fees rates,splits,← Nat.add_assoc]

end Ghost.Grouped

#print axioms Ghost.Grouped.assemble
#print axioms Ghost.Grouped.paired
#print axioms Ghost.Grouped.balance
#print axioms Ghost.Grouped.bounds
#print axioms Ghost.Grouped.ports
#print axioms Ghost.Grouped.inOrder
#print axioms Ghost.Grouped.atIndex
#print axioms Ghost.Grouped.certifiedEffects
#print axioms Ghost.Grouped.receipt
