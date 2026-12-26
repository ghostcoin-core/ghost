import SearchSparse
import SearchCommit

namespace Ghost.Writes.Search
open Ghost.Writes.IndexSlots

abbrev Read := Coordinate → Nat

-- The limit is the count for a marker set and the fixed capacity for
-- a lookup. Only occupied positions and reachable references are needed.
structure Loaded (read : Read) (limit : Nat) (here : Coordinate) (t : Tree) : Prop where
  cells : ∀ e ∈ graph here t, read e.1 = e.2
  leaf : ∀ p, contains p t → p.pos < limit ∧ read (.leaf p.pos valueField) = p.key
  branch : ∀ id f, Coordinate.branch id f ∈ names (inside t) → 0 < id ∧ id < limit
  bound : limit ≤ 2^40

variable {read : Read} {limit floor id i : Nat} {here : Coordinate} {t l r : Tree}

theorem storedView {ix} (ok : Sparse ix t) (addr : Address) (db : Store)
    (state : Holds addr db (graph start t)) (bound : limit ≤ 2^40)
    (keys : ∀ pos key, Links.Entry ix pos key →
      pos < limit ∧ db (addr (.leaf pos valueField)) = key) :
    Loaded (fun c => db (addr c)) limit start t := by
  refine ⟨state, fun p h => keys _ _ ((ok.listed p).mp h), ?_, bound⟩
  intro id field mem
  obtain ⟨positive,x,present⟩ := ok.live id field (List.mem_cons_of_mem _ mem)
  exact ⟨positive,(keys _ _ present).1⟩

theorem target (h : Loaded read limit here t) : read here = ref t :=
  h.cells (here,ref t) (by simp [graph])

theorem children (h : Loaded read limit here (.branch id i l r)) :
    (0 < id ∧ id < limit) ∧ read (.branch id 0) = i ∧
    Loaded read limit (.branch id 1) l ∧ Loaded read limit (.branch id 2) r := by
  refine ⟨h.branch id 0 (by simp [names,inside]),
    h.cells (.branch id 0,i) (by simp [graph,inside]), ?_, ?_⟩
  · refine ⟨?_, fun p mem => h.leaf p (.inl mem), ?_, h.bound⟩
    · exact fun e mem => h.cells e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ mem)))
    · intro j f mem
      apply h.branch j f
      simp [names,inside,show Coordinate.branch j f ∈ (inside l).map Prod.fst from mem]
  · refine ⟨?_, fun p mem => h.leaf p (.inr mem), ?_, h.bound⟩
    · exact fun e mem => h.cells e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ mem)))
    · intro j f mem
      apply h.branch j f
      simp [names,inside,show Coordinate.branch j f ∈ (inside r).map Prod.fst from mem]

theorem leafWord (p : Point) : ref (.leaf p) = p.pos * 2 := by
  simp [ref, Nat.shiftLeft_eq]

theorem branchWord (id i : Nat) (l r : Tree) : ref (.branch id i l r) = id * 2 + 1 := by
  rw [ref, ←Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2^1)]
  simp [Nat.shiftLeft_eq]

theorem pointerWidth (h : Loaded read limit here t) : read here < 2^64 := by
  have bound := h.bound
  rw [target h]
  cases t with
  | leaf p =>
    have pos := (h.leaf p rfl).1
    rw [leafWord]
    omega
  | branch id i l r =>
    have pos := (children h).1.2
    rw [branchWord]
    omega

structure Observed where
  source : Coordinate
  id : Nat
  level : Nat
  dir : Bool
  deriving DecidableEq

def strip (s : Step) : Observed :=
  ⟨s.source.reference, ref s.source.subtree / 2, s.level, s.dir⟩

abbrev Walk := Nat × Coordinate × List Observed
def record (w : Trip) : Walk := (w.found.pos, w.last, w.path.map strip)

-- Read the encoded words with the same branch, count, depth and bit
-- guards as the two walks. A second walk omits the monotonicity check.
def walkWords (read : Read) (limit q : Nat) (strict : Bool)
    (minimum : Nat) (curr : Coordinate) (fuel : Nat) : Option Walk :=
  let ptr := read curr
  let id := ptr / 2
  if ptr % 2 = 1 then
    match fuel with
    | 0 => none
    | n+1 =>
      if id = 0 ∨ id ≥ limit then none
      else
        let b := read (.branch id bitField)
        if b ≥ width ∨ (strict ∧ b < minimum) then none
        else
          let dir := turn q b
          (walkWords read limit q strict (b+1) (child id dir) n).map
            (fun w => (w.1,w.2.1,⟨curr,id,b,dir⟩ :: w.2.2))
  else if strict ∧ id ≥ limit then none else some (id,curr,[])

def maxWords (read : Read) (limit ptr fuel : Nat) : Option Nat :=
  let id := ptr / 2
  if ptr % 2 = 1 then
    match fuel with
    | 0 => none
    | n+1 =>
      if id = 0 ∨ id ≥ limit then none
      else maxWords read limit (read (child id (rightmost false true))) n
  else if id ≥ limit then none else some id

theorem liveWalk (s : Sound floor t) (h : Loaded read limit here t)
    (q : Nat) (strict : Bool) {fuel : Nat} (enough : 256 ≤ fuel + floor) :
    walkWords read limit q strict floor here fuel = some (record (visit q here t)) := by
  induction s generalizing here fuel with
  | @leaf floor p _ _ _ =>
    have inside := (h.leaf p rfl).1
    rw [walkWords.eq_def, target h, leafWord]
    simp [Nat.not_le.mpr inside, visit, record]
  | @branch floor j b a z le small sa sz _ _ _ ihl ihr =>
    obtain ⟨⟨positive,bound⟩,stored,left,right⟩ := children h
    cases fuel with
    | zero => omega
    | succ n =>
      have room : 256 ≤ n + (b+1) := by omega
      have ne : j ≠ 0 := Nat.ne_of_gt positive
      rw [walkWords, target h, branchWord]
      have split : (j*2+1)/2 = j := by omega
      have tag : (j*2+1)%2 = 1 := by omega
      cases dir : turn q b
      · have step := ihl left room
        simp [split, tag, ne, Nat.not_le.mpr bound, bitField, stored, width,
          Nat.not_le.mpr small, Nat.not_lt.mpr le, dir, visit, push, record,
          child, childField, step, strip, branchWord]
      · have step := ihr right room
        simp [split, tag, ne, Nat.not_le.mpr bound, bitField, stored, width,
          Nat.not_le.mpr small, Nat.not_lt.mpr le, dir, visit, push, record,
          child, childField, step, strip, branchWord]

theorem liveMax (s : Sound floor t) (h : Loaded read limit here t)
    {fuel : Nat} (enough : 256 ≤ fuel + floor) :
    maxWords read limit (read here) fuel = some (maximum t).pos := by
  induction s generalizing here fuel with
  | @leaf floor p _ _ _ =>
    have inside := (h.leaf p rfl).1
    rw [maxWords.eq_def, target h, leafWord]
    simp [Nat.not_le.mpr inside, maximum]
  | @branch floor j b a z le small sa sz _ _ _ _ ihr =>
    obtain ⟨⟨positive,bound⟩,_,_,right⟩ := children h
    cases fuel with
    | zero => omega
    | succ n =>
      have room : 256 ≤ n + (b+1) := by omega
      have ne : j ≠ 0 := Nat.ne_of_gt positive
      rw [maxWords, target h, branchWord]
      have split : (j*2+1)/2 = j := by omega
      have tag : (j*2+1)%2 = 1 := by omega
      simp [split, tag, ne, Nat.not_le.mpr bound, rightmost, maximum, child,
        childField, ihr right room]

#print axioms storedView
#print axioms target
#print axioms children
#print axioms leafWord
#print axioms branchWord
#print axioms pointerWidth
#print axioms liveWalk
#print axioms liveMax

end Ghost.Writes.Search
