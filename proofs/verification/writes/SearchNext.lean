import SearchInsert

namespace Ghost.Writes.Search
open Ghost.Writes.IndexSlots
open Ghost.Opening (Index Cell insertCell)

def keys : Tree → List Entry
  | .leaf p => [(.leaf p.pos valueField, p.key)]
  | .branch _ _ l r => keys l ++ keys r

theorem keyNamed {t : Tree} {p : Point} (present : contains p t) :
    (Coordinate.leaf p.pos valueField,p.key) ∈ keys t := by
  induction t with
  | leaf => cases present; exact List.mem_singleton_self _
  | branch _ _ _ _ left right => exact List.mem_append.mpr (Or.imp left right present)

theorem keyWritten (x : IndexSlots.Insertion) :
    (Coordinate.leaf x.added valueField,x.key) ∈ headers x := by
  simp [headers]

theorem headerKey (x : IndexSlots.Insertion) {e : Entry} {pos : Nat}
    (mem : e ∈ headers x) (same : e.1 = .leaf pos valueField) :
    x.added = pos ∧ x.key = e.2 := by
  cases h : x.layout <;> simp [headers, h] at mem <;>
    rcases mem with (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    simp [valueField, nextField, pointerField, extraField] at same <;> exact ⟨same,rfl⟩

theorem streamKey (rules : Paired.Rules Nat) (addr : Address) (db : Store)
    (x : IndexSlots.Insertion) {e : Entry} {pos : Nat}
    (mem : e ∈ stream rules addr db x) (same : e.1 = .leaf pos valueField)
    (spot : Focus) (incoming : indexPart spot.reference) (selected : x.reference = spot.reference) :
    x.added = pos ∧ x.key = e.2 := by
  rcases List.mem_append.mp mem with other | link
  · rcases List.mem_append.mp other with header | node
    · exact headerKey x header same
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp node
      contradiction
  · simp [links] at link
    rcases link with rfl | rfl | rfl | rfl
    · contradiction
    · contradiction
    · contradiction
    · change x.reference = _ at same
      rw [←selected,same] at incoming
      contradiction

variable {ix : Index} {e low : Point} {old : Cell} {t u : Tree} {d : Nat} {spot : Focus}

theorem hasIncoming (rewrite : Rewrite spot e d (graph start t) (graph start u)) :
    indexPart spot.reference := by
  obtain ⟨rest,prior,_⟩ := rewrite
  exact onlyIndex start t trivial (e := oldWord spot)
    (prior.mem_iff.mpr List.mem_cons_self)

theorem readKeys (plan : Opening.Insertion ix low.pos e.pos e.key old)
    (edit : Rewrite spot e d (graph start t) (graph start u))
    (layout : Layout) (extra : Nat) (hashLeaf : Cell → Nat)
    (rules : Paired.Rules Nat) (derive : Derive) (tag : List Nat) (db : Store)
    (oldKeys : ∀ i k, Links.Entry ix i k → db (direct derive tag (.leaf i valueField)) = k)
    (aligned : Sparse (insertCell ix low.pos e.pos e.key extra old) u)
    (apart : Separate (direct derive tag) (keys u)
      (stream rules (direct derive tag) db (insertion layout hashLeaf e low old extra d spot))) :
    let next := insertCell ix low.pos e.pos e.key extra old
    let x := insertion layout hashLeaf e low old extra d spot
    let result := (flush (ready rules derive tag db x)).foldl store db
    ∀ i k, Links.Entry next i k → result (direct derive tag (.leaf i valueField)) = k := by
  let x := insertion layout hashLeaf e low old extra d spot
  let addr := direct derive tag
  intro next _x _out i k mem
  have key := keyNamed ((aligned.listed ⟨i,k⟩).mpr mem)
  unfold _out _x
  rw [samePlan, reference, commitResult]
  apply replay
  · intro w written eq
    obtain ⟨b, scheduled, rfl⟩ := List.mem_map.mp written
    have same : b.1 = .leaf i valueField := apart _ key b scheduled eq
    obtain ⟨pos,value⟩ := streamKey rules addr db x scheduled same spot (hasIncoming edit) rfl
    have also : Links.Entry next i b.2 :=
      (Links.updated plan).mpr (.inl ⟨pos.symm,value.symm⟩)
    exact Links.oneKey also mem
  · rcases (Links.updated plan).mp mem with ⟨rfl,rfl⟩ | prior
    · exact .inr (List.mem_map.mpr ⟨(.leaf x.added valueField,x.key),
        List.mem_append_left _ (List.mem_append_left _ (keyWritten x)), rfl⟩)
    · exact .inl (oldKeys _ _ prior)

theorem nextView {limit : Nat} (ok : Sparse ix t) (chain : Links.Chain ix)
    (plan : Opening.Insertion ix low.pos e.pos e.key old)
    (bound : e.pos < 2^40)
    (apart : Apart e.key d (visit e.key start t).found.key)
    (layout : Layout) (extra : Nat) (hashLeaf : Cell → Nat)
    (rules : Paired.Rules Nat) (derive : Derive) (tag : List Nat) (db : Store)
    (loaded : Loaded (fun c => db (direct derive tag c)) limit start t) :
    let addr := direct derive tag
    let next := splice e d t
    let atSplit := focus (visit e.key start t) d
    let x := insertion layout hashLeaf e low old extra d atSplit
    let out := (flush (ready rules derive tag db x)).foldl store db
    Separate addr (graph start next ++ keys next) (stream rules addr db x) →
    Loaded (fun c => out (addr c)) (max limit (e.pos+1)) start next := by
  intro addr next atSplit x out sep
  have edit := pointerUpdate t start e d
  have ordered := sparseAfter ok chain (low := low) bound plan extra apart
  have prior : Holds addr db (graph start t) := loaded.cells
  have endState : Holds addr out (graph start next) :=
    graphWritten rules derive tag db x t next e d atSplit edit
      (referenceWords _ _ _ _ _ _ _ _) ordered.unique prior
      (fun a ha => sep a (List.mem_append_left _ ha))
  have earlier := fun i k (h : Links.Entry ix i k) =>
    loaded.leaf ⟨i,k⟩ ((ok.listed _).mpr h)
  have updated := readKeys (low := low) plan edit layout extra hashLeaf rules derive tag db
    (fun i k h => (earlier i k h).2) ordered
    (fun a ha => sep a (List.mem_append_right _ ha))
  apply storedView ordered addr out endState (by have := loaded.bound; omega)
  intro i k key
  refine ⟨?_, updated i k key⟩
  rcases (Links.updated plan).mp key with ⟨rfl,_⟩ | old
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
  · exact Nat.lt_of_lt_of_le (earlier _ _ old).1 (Nat.le_max_left _ _)

theorem liveNeighbor {limit q : Nat} {read : Read} (ok : Sparse ix t) (chain : Links.Chain ix)
    (loaded : Loaded read limit start t) (positive : Opening.positive q) :
    ∃ p : Point, belowWords read limit q = some p.pos ∧ Links.Entry ix p.pos p.key ∧ p.key < q ∧
      ∀ i k, Links.Entry ix i k → k < q → k ≤ p.key := by
  obtain ⟨p,result,h⟩ := canonicalLow ok chain positive
  exact ⟨p, by rw [readBelow ok.sound loaded, result]; rfl, h⟩

#print axioms keyNamed
#print axioms keyWritten
#print axioms headerKey
#print axioms streamKey
#print axioms hasIncoming
#print axioms readKeys
#print axioms nextView
#print axioms liveNeighbor

end Ghost.Writes.Search
