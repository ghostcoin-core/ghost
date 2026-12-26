import SearchAnswer

namespace Ghost.Writes.Search
open Ghost.Writes.IndexSlots
open Ghost.Opening

def revised (e : Point) (old : Cell) : Cell :=
  {old with next := e.key, nextIndex := e.pos}

def added (e : Point) (old : Cell) (extra : Nat) : Cell :=
  ⟨e.key, old.next, old.nextIndex, extra⟩

-- The leaf hash operation is shared by the two paths and remains opaque.
def insertion (layout : Layout) (hashLeaf : Cell → Nat) (e low : Point)
    (old : Cell) (extra d : Nat) (spot : Focus) : IndexSlots.Insertion where
  layout := layout
  low := low.pos
  added := e.pos
  key := e.key
  oldNext := old.next
  oldIndex := old.nextIndex
  extra := extra
  lowHash := hashLeaf (revised e old)
  addedHash := hashLeaf (added e old extra)
  differingBit := d
  right := turn e.key d
  subtree := ref spot.subtree
  reference := spot.reference

theorem referenceWords (layout : Layout) (hashLeaf : Cell → Nat) (e low : Point)
    (old : Cell) (extra d : Nat) (spot : Focus) :
    links (insertion layout hashLeaf e low old extra d spot) = replace e d spot := by
  cases h : turn e.key d <;> simp [links, insertion, replace, h, bitField, childField]

theorem bothCells {ix : Index} {e low : Point} {old : Cell} (extra : Nat)
    (h : Opening.Insertion ix low.pos e.pos e.key old) :
    let next := insertCell ix low.pos e.pos e.key extra old
    next low.pos = some (revised e old) ∧ next e.pos = some (added e old extra) := by
  simp [insertCell, different h, revised, added]

-- The input includes the existing linked history and a free key and
-- position. Both the point and the overwritten reference are conclusions.
theorem searchToInsert {a s ix t} (history : Indexed a s ix) (ok : Sparse ix t)
    (e : Point) (range : positive e.key) (unused : vacant s a e.key)
    (bound : e.pos < 2^40) (fresh : ix e.pos = none)
    (layout : Layout) (extra : Nat) (hashLeaf : Cell → Nat) (rules : Paired.Rules Nat)
    (derive : Derive) (tag : List Nat) (db : Store) :
    let w := visit e.key start t
    let d := splitAt e.key w
    let atSplit := focus w d
    let nextTree := splice e d t
    ∃ low old,
      let next := insertCell ix low.pos e.pos e.key extra old
      let x := insertion layout hashLeaf e low old extra d atSplit
      let batch := ready rules derive tag db x
      let ordinary := reference rules derive tag db x
      let addr := direct derive tag
      lowLeaf e.key w = some (some low, atSplit) ∧ below e.key w = some low ∧
      (∀ read limit, Loaded read limit start t →
        lowWords read limit e.key = some ⟨low.pos,d,atSplit.reference,ref atSplit.subtree⟩ ∧
        belowWords read limit e.key = some low.pos) ∧
      old.key = low.key ∧ Opening.Insertion ix low.pos e.pos e.key old ∧
      next low.pos = some (revised e old) ∧ next e.pos = some (added e old extra) ∧
      Links.Chain next ∧ Sparse next nextTree ∧
      links x = replace e d atSplit ∧
      flush batch = flush ordinary ∧ batch.order = ordinary.order ∧ batch.words = ordinary.words ∧
      batch.order.Nodup ∧ (flush batch).length ≤ IndexSlots.reserve ∧
      (∀ k ∈ batch.order, ∃ v, batch.words k = some v) ∧
      (Holds addr db (graph start t) →
        Separate addr (graph start nextTree) (stream rules addr db x) →
        Holds addr ((flush batch).foldl store db) (graph start nextTree)) ∧
      (∀ wrote out, Spend.markSpent s (markerSlot a e.key) = some wrote →
        Preserved a wrote out → Indexed a out next) := by
  have exactIndex := indexAgreement history
  have chain := Links.allLinked history
  have missing : ¬ ∃ v, Stored ix e.key v := fun has =>
    ((exactIndex.present _ range).mp has) unused
  obtain ⟨apart, low, old, found, answer, key, plan⟩ := foundGap ok chain range missing fresh
  let d := splitAt e.key (visit e.key start t)
  let spot := focus (visit e.key start t) d
  let x := insertion layout hashLeaf e low old extra d spot
  have membership := (ok.listed low).mpr ⟨old,plan.before,key⟩
  have lowBound := (limits ok.sound membership).2
  have ordered := sparseAfter ok chain (low := low) bound plan extra apart
  have cells := bothCells (e := e) (low := low) extra plan
  have exactWords := referenceWords layout hashLeaf e low old extra d spot
  obtain ⟨output, order, values, once, capacity, defined⟩ :=
    fullInsert rules derive tag db x lowBound bound
  refine ⟨low, old, found, answer, ?_, key, plan, cells.1, cells.2, Links.linkInsert exactIndex chain plan,
    ordered, exactWords, output, order, values, once, capacity, defined, ?_, ?_⟩
  · intro read limit loaded
    rw [readLow ok.sound loaded, readBelow ok.sound loaded, found, answer]
    exact ⟨rfl,rfl⟩
  · exact graphWritten rules derive tag db x t _ e d spot (pointerUpdate t start e d)
      exactWords ordered.unique
  · intro wrote out slot kept
    exact .write history plan slot kept

#print axioms referenceWords
#print axioms bothCells
#print axioms searchToInsert

end Ghost.Writes.Search
