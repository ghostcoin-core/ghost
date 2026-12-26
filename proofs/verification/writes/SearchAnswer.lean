import SearchRead

namespace Ghost.Writes.Search
open Ghost.Writes.IndexSlots

variable {read : Read} {limit floor : Nat} {here : Coordinate} {t : Tree}

def AtReference (read : Read) (limit : Nat) (whereAt : Focus) :=
  read whereAt.reference = ref whereAt.subtree ∧
    maxWords read limit (read whereAt.reference) width = some (maximum whereAt.subtree).pos

theorem presentSpot (s : Sound floor t) (h : Loaded read limit here t) :
    AtReference read limit ⟨here,t⟩ :=
  ⟨target h, liveMax s h (Nat.le_add_right _ floor)⟩

theorem selectedSpot (s : Sound floor t) (h : Loaded read limit here t) (q d : Nat) :
    AtReference read limit (focus (visit q here t) d) := by
  induction s generalizing here with
  | leaf a b c => exact presentSpot (.leaf a b c) h
  | @branch n j i l r le small sl sr common left right ihl ihr =>
    by_cases more : i < d
    · cases dir : turn q i
      · simp only [visit, dir, Bool.false_eq_true, if_false, traceHead, more, if_true]
        exact ihl (children h).2.2.1
      · simp only [visit, dir, if_true, traceHead, more]
        exact ihr (children h).2.2.2
    · simp only [visit, traceHead, more, if_false]
      exact presentSpot (.branch le small sl sr common left right) h

theorem earlierSpot (s : Sound floor t) (h : Loaded read limit here t) (q : Nat)
    (step : Step) (mem : step ∈ (visit q here t).path) :
    maxWords read limit (read (child (strip step).id (earlier false true))) width =
      some (maximum step.before).pos := by
  induction s generalizing here with
  | leaf => contradiction
  | @branch n j i l r _ _ sl sr _ _ _ ihl ihr =>
    obtain ⟨_,_,left,right⟩ := children h
    have head := liveMax sl left (Nat.le_add_right 256 (i+1))
    have split : (j*2+1)/2 = j := by omega
    cases dir : turn q i
    · simp only [visit, dir, Bool.false_eq_true, if_false, push, List.mem_cons] at mem
      rcases mem with rfl | next
      · simp only [strip, branchWord, split]
        exact head
      · exact ihl left next
    · simp only [visit, dir, if_true, push, List.mem_cons] at mem
      rcases mem with rfl | next
      · simp only [strip, branchWord, split]
        exact head
      · exact ihr right next

def lastWords (read : Read) (limit : Nat) (path : List Observed) : Option Nat :=
  (path.reverse.find? (fun s => !skip s.dir)).bind fun s =>
    maxWords read limit (read (child s.id (earlier false true))) width

theorem precedingWords (s : Sound floor t) (h : Loaded read limit here t) {q : Nat}
    (path : List Step) (sub : path ⊆ (visit q here t).path) :
    lastWords read limit (path.map strip) = (previous path).map Point.pos := by
  unfold lastWords previous
  rw [←List.map_reverse, List.find?_map]
  change ((path.reverse.find? (fun s => !skip s.dir)).map strip).bind _ = _
  cases hit : path.reverse.find? (fun s => !skip s.dir) with
  | none => rfl
  | some step =>
    have mem := List.mem_reverse.mp (List.mem_of_find?_eq_some hit)
    exact earlierSpot s h q step (sub mem)

def atWord (w : Walk) (d : Nat) :=
  (((w.2.2.dropWhile (fun s => advance s.level d)).head?).map Observed.source).getD w.2.1

theorem pointerWords (w : Trip) (d : Nat) :
    atWord (record w) d = (focus w d).reference := by
  unfold atWord record focus
  rw [List.dropWhile_map, List.head?_map]
  change ((((w.path.dropWhile (fun s => advance s.level d)).head?).map strip).map
    Observed.source).getD _ = _
  cases (w.path.dropWhile (fun s => advance s.level d)).head? <;> rfl

def candidateWords (read : Read) (limit : Nat) (w : Walk) (d : Nat) (take : Bool) :=
  if take then maxWords read limit (read (atWord w d)) width
  else lastWords read limit (w.2.2.takeWhile (fun s => advance s.level d))

theorem decision (s : Sound floor t) (h : Loaded read limit here t)
    (q d : Nat) (take : Bool) :
    let w := visit q here t
    candidateWords read limit (record w) d take = (candidate w d take).map Point.pos := by
  cases take
  · simp only [candidateWords, candidate, Bool.false_eq_true, if_false, record, List.takeWhile_map]
    exact precedingWords s h (q := q) _ (List.takeWhile_subset _)
  · simp only [candidateWords, candidate, if_true, pointerWords, Option.map_some]
    exact (selectedSpot s h q d).2

structure Prepared where
  position : Nat
  bit : Nat
  reference : Coordinate
  displaced : Nat
  deriving DecidableEq

def prepareWords (read : Read) (limit q : Nat) (w : Walk) : Option Prepared := do
  let found := read (.leaf w.1 valueField)
  if spent found q then none else
    let d := scan q found 0 width
    let pointer := atWord w d
    let old := read pointer
    let low ← candidateWords read limit w d (fromSubtree (turn q d))
    return ⟨low,d,pointer,old⟩

def lowWords (read : Read) (limit q : Nat) :=
  (walkWords read limit q true 0 start width).bind (prepareWords read limit q)

def belowWords (read : Read) (limit q : Nat) : Option Nat := do
  let first ← walkWords read limit q true 0 start width
  if repeatWalk (spent (read (.leaf first.1 valueField)) q) then
    let second ← walkWords read limit q false 0 start width
    lastWords read limit second.2.2
  else
    (prepareWords read limit q first).map Prepared.position

theorem prepared (s : Sound 0 t) (h : Loaded read limit start t) (q : Nat) :
    let w := visit q start t
    let d := splitAt q w
    prepareWords read limit q (record w) =
      (lowLeaf q w).bind (fun result => result.1.map
        (fun p => ⟨p.pos,d,result.2.reference,ref result.2.subtree⟩)) := by
  have key := (h.leaf _ (resultIn t q start)).2
  have slot := (selectedSpot s h q (splitAt q (visit q start t))).1
  have hit : read (.leaf (record (visit q start t)).1 valueField) =
      (visit q start t).found.key := key
  simp only [prepareWords, hit, lowLeaf, pointerWords, decision s h]
  unfold splitAt at *
  rw [slot]
  split
  · rfl
  · simp only [Option.bind_some, Option.bind_eq_bind]
    cases candidate (visit q start t) (scan q (visit q start t).found.key 0 width)
      (fromSubtree (turn q (scan q (visit q start t).found.key 0 width))) <;> rfl

theorem readLow (s : Sound 0 t) (h : Loaded read limit start t) (q : Nat) :
    let w := visit q start t
    let d := splitAt q w
    lowWords read limit q =
      (lowLeaf q w).bind (fun result => result.1.map
        (fun p => ⟨p.pos,d,result.2.reference,ref result.2.subtree⟩)) := by
  unfold lowWords
  rw [liveWalk s h q true (by exact Nat.le_refl _)]
  exact prepared s h q

theorem readBelow (s : Sound 0 t) (h : Loaded read limit start t) (q : Nat) :
    belowWords read limit q = (below q (visit q start t)).map Point.pos := by
  have hit : read (.leaf (record (visit q start t)).1 valueField) =
      (visit q start t).found.key := (h.leaf _ (resultIn _ _ _)).2
  have enough : 256 ≤ width + 0 := Nat.le_refl _
  simp only [belowWords, liveWalk s h q true enough, liveWalk s h q false enough,
    Option.bind_eq_bind, Option.bind_some, hit, below]
  split
  · exact precedingWords s h (q := q) _ (fun _ x => x)
  · rw [prepared s h]
    cases lowLeaf q (visit q start t) with
    | none => rfl
    | some answer => obtain ⟨p,_⟩ := answer; cases p <;> rfl

#print axioms presentSpot
#print axioms selectedSpot
#print axioms earlierSpot
#print axioms precedingWords
#print axioms pointerWords
#print axioms decision
#print axioms prepared
#print axioms readLow
#print axioms readBelow

end Ghost.Writes.Search
