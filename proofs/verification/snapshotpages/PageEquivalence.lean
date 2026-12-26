import PageHints
import PageHistory
import PageWitness

namespace Ghost.SnapshotPages

def collected (pages : List (List Note)) (ops : List Nat) :=
  let read := fun i : Nat => pages[i]?.getD []
  (materialize pages.length read ops).map (fun row => row.getD [])

theorem stableHistory (pages : List (List Note)) :
    collected pages (visits pages.length) = pages := by
  unfold collected materialize
  dsimp only
  apply List.ext_getElem
  · simp
  intro i _ hi
  rw [List.getElem_map, List.getElem_map, List.getElem_range,
      orderedCover, finalSlot _ _ _ (List.mem_range.mpr hi)]
  simp only [Option.getD_some, List.getElem?_eq_getElem hi]

theorem stablePrevious (pages : List (List Note)) :
    collected pages (oldVisits pages.length) = pages := by
  unfold collected
  dsimp only
  rw [← samePages]
  exact stableHistory pages

theorem shiftFits (pos k : Nat) (small : pos < 2^32) :
    pos >>> k < 2^64 := by
  have := Nat.shiftRight_le pos k
  omega

abbrev Builder := Nat → Siblings → Siblings → Bool → List Bytes → List Bytes

def witnessRows (build : Builder) (pages : List (List Note)) (lower : Nat → Siblings)
    (upper : Siblings) (withLeaf : Bool) :=
  pages.zipIdx.flatMap fun (page, p) =>
    build p (lower p) upper withLeaf (page.map Note.leaf)

theorem sameRows (pages : List (List Note)) (lower : Nat → Siblings)
    (upper : Siblings) (withLeaf : Bool) :
    witnessRows sharedPage pages lower upper withLeaf =
      witnessRows priorPage pages lower upper withLeaf := by
  have eq : sharedPage = priorPage := by
    funext p l u b xs
    exact sameWitnesses p l u b xs
  rw [eq]

structure Records where
  notes : List Bytes
  witnesses : List Bytes
  hints : HintInput
  deriving DecidableEq, Repr

def previous (t : Tree) (lower : Nat → Siblings) (upper : Siblings) (withLeaf : Bool) :=
  let pages := collected t.pages (oldVisits t.pages.length)
  -- The previous hint builder ran its own read of the same stable tree.
  let second := collected t.pages (oldVisits t.pages.length)
  Records.mk (pages.flatten.map packed) (witnessRows priorPage pages lower upper withLeaf)
    (directHints {t with pages := second})

def current (t : Tree) (lower : Nat → Siblings) (upper : Siblings) (withLeaf : Bool) :
    Except HintError Records :=
  let pages := collected t.pages (visits t.pages.length)
  (checkedHints {t with pages}).map fun h =>
    ⟨pages.flatten.map packed, witnessRows sharedPage pages lower upper withLeaf, h⟩

theorem snapshotEquivalent (t : Tree) (valid : t.valid) (lower : Nat → Siblings)
    (upper : Siblings) (withLeaf : Bool) :
    current t lower upper withLeaf = .ok (previous t lower upper withLeaf) := by
  unfold current previous
  rw [stableHistory, stablePrevious]
  dsimp only
  rw [hintInputs t valid, sameRows]
  rfl

#print axioms stableHistory
#print axioms stablePrevious
#print axioms shiftFits
#print axioms sameRows
#print axioms snapshotEquivalent

end Ghost.SnapshotPages
