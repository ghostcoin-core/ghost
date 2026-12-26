import SearchReferences
import LinkInsert

namespace Ghost.Writes.Search
open Ghost.Writes.IndexSlots
open Ghost.Opening

-- Link the reachable search tree to the same sparse position map used
-- by the marker and lookup proofs. Each internal ID is an occupied,
-- non-sentinel position. Positions need not be contiguous.
structure Sparse (ix : Index) (t : Tree) : Prop where
  sound : Sound 0 t
  listed : ∀ p, contains p t ↔ Links.Entry ix p.pos p.key
  unique : (names (graph start t)).Nodup
  live : ∀ id field, Coordinate.branch id field ∈ names (graph start t) →
    0 < id ∧ ∃ key, Links.Entry ix id key

variable {ix : Index} {t : Tree} {q : Nat} {e low : Point} {old : Cell}

theorem initial (extra : Nat) : Sparse (sentinel extra) (.leaf ⟨0,0⟩) := by
  refine ⟨.leaf (by decide) (by decide) (by decide), ?_, by simp [graph, inside, names], ?_⟩
  · rintro ⟨pos,key⟩
    by_cases h : pos = 0 <;> simp [contains, Links.Entry, sentinel, h, eq_comm]
  · simp [graph, inside, names, start]

theorem base (ok : Sparse ix t) (chain : Links.Chain ix) : contains ⟨0,0⟩ t :=
  (ok.listed _).mpr chain.base

theorem freeId (ok : Sparse ix t) (fresh : ix e.pos = none) :
    Unused e.pos (graph start t) := by
  intro field mem
  obtain ⟨_, _, c, found, _⟩ := ok.live _ _ mem
  rw [fresh] at found
  contradiction

theorem emptyKey (ok : Sparse ix t) (absent : ¬ ∃ v, Stored ix q v) :
    ∀ p, contains p t → p.key ≠ q := by
  intro p mem eq
  obtain ⟨cell, found, key⟩ := (ok.listed p).mp mem
  exact absent ⟨_, _, _, found, key.trans eq, rfl⟩

theorem duplicateKey (ok : Sparse ix t) (q : Nat) :
    lowLeaf q (visit q start t) = none ↔ ∃ v, Stored ix q v := by
  rw [duplicate ok.sound]
  constructor
  · rintro ⟨p,mem,eq⟩
    obtain ⟨cell, found, key⟩ := (ok.listed p).mp mem
    exact ⟨_,_,_,found,key.trans eq,rfl⟩
  · rintro ⟨_,pos,c,mem,eq,_⟩
    exact ⟨⟨pos,q⟩, (ok.listed _).mpr ⟨c,mem,eq⟩,rfl⟩

theorem canonicalLow (ok : Sparse ix t) (chain : Links.Chain ix) (range : positive q) :
    ∃ p, below q (visit q start t) = some p ∧ Links.Entry ix p.pos p.key ∧ p.key < q ∧
      ∀ i key, Links.Entry ix i key → key < q → key ≤ p.key := by
  obtain ⟨p,h,inTree,lt,best⟩ := positiveQuery ok.sound start (base ok chain) range.1 range.2
  exact ⟨p,h,(ok.listed p).mp inTree,lt,fun i key entry =>
    best ⟨i,key⟩ ((ok.listed _).mpr entry)⟩

-- The predecessor theorem supplies exactly the open interval required
-- by the existing ordered-link insertion rule, including a closing link.
theorem foundGap (ok : Sparse ix t) (chain : Links.Chain ix) (range : positive e.key)
    (absent : ¬ ∃ v, Stored ix e.key v) (fresh : ix e.pos = none) :
    let w := visit e.key start t
    let d := splitAt e.key w
    Apart e.key d w.found.key ∧
    ∃ low old, lowLeaf e.key w = some (some low, focus w d) ∧
      below e.key w = some low ∧ old.key = low.key ∧
      Insertion ix low.pos e.pos e.key old := by
  obtain ⟨apart, p, out, query, mem, lt, best⟩ :=
    selected ok.sound start (base ok chain) range.1 range.2 (emptyKey ok absent)
  obtain ⟨c, found, key⟩ := (ok.listed p).mp mem
  refine ⟨apart,p,c,out,query,key,found,fresh,⟨key ▸ lt, ?_⟩,range⟩
  obtain ⟨_, larger, link⟩ := chain.linked _ _ found
  rcases larger with next | zero
  · left
    have linked := (ok.listed ⟨c.nextIndex,c.next⟩).mpr link
    have ne : c.next ≠ e.key := emptyKey ok absent _ linked
    have noBetween : c.next < e.key → c.next ≤ p.key := best _ linked
    omega
  · exact Or.inr zero

theorem sparseAfter (ok : Sparse ix t) (chain : Links.Chain ix)
    (bound : e.pos < 2^40)
    (plan : Insertion ix low.pos e.pos e.key old) (extra : Nat)
    (apart : Apart e.key d (visit e.key start t).found.key) :
    Sparse (insertCell ix low.pos e.pos e.key extra old) (splice e d t) := by
  have away := freeId ok (e := e) plan.fresh
  have edit := pointerUpdate t start e d
  refine ⟨remainsOrdered ok.sound start (Nat.zero_le _) plan.range.2 bound apart,
          ?_, noClash edit ok.unique away, ?_⟩
  · rintro ⟨pos,key⟩
    rw [allMembers, Links.updated plan]
    cases e
    simp [ok.listed]
  · intro id field mem
    rw [(inventory edit).mem_iff] at mem
    have live : 0 < e.pos := by
      obtain ⟨c, found, _⟩ := chain.base
      have fresh := plan.fresh
      have : e.pos ≠ 0 := by
        intro eq
        rw [eq, found] at fresh
        contradiction
      omega
    by_cases same : id = e.pos
    · exact ⟨same ▸ live, e.key, (Links.updated plan).mpr (.inl ⟨same,rfl⟩)⟩
    · have before : Coordinate.branch id field ∈ names (graph start t) := by
        simpa [same] using mem
      obtain ⟨nonzero,key,h⟩ := ok.live _ _ before
      exact ⟨nonzero,key,(Links.updated plan).mpr (.inr h)⟩

#print axioms initial
#print axioms base
#print axioms freeId
#print axioms emptyKey
#print axioms duplicateKey
#print axioms canonicalLow
#print axioms foundGap
#print axioms sparseAfter

end Ghost.Writes.Search
