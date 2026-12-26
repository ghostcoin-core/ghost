import Readback
import ImportPublish
import ChoiceChain

namespace Ghost.Choice

-- The read observation is made at fork choice, after the candidate's
-- write. The current head is the one observed by writeBlockAndSetHead.
structure Step where
  store : Storage.Input
  pub : Publication.Input
  prior : Storage.Store
  after : Storage.Store
  height : Nat
  retain : Option (Bool × Bool)
  draw : Bool

def race (x : Step) : Race :=
  ⟨x.after ⟨.td, some x.height, x.pub.current⟩,
   x.after ⟨.td, some x.store.block.height, x.store.block.hash⟩,
   x.height, x.store.block.height, x.retain, x.draw⟩

-- Relate actual calls, including their short circuits. A critical batch
-- failure has no ordinary return value to feed to the publication path.
structure Linked (x : Step) : Prop where
  hash : x.pub.hash = x.store.block.hash
  parent : x.pub.parent = x.store.block.parent
  returned : match (Storage.writeBlockWithState x.store).exit with
    | .critical => False
    | .error _ id => x.pub.writeError = some id
    | .success => x.pub.writeError = none
  compared : x.pub.writeError = none →
    (nodeChoice (race x)).pick =
      if x.pub.choiceError = none then some x.pub.selected else none

def stored (x : Step) := (Storage.writeBlockWithState x.store).exit = .success

theorem writeIff (x : Step) (h : Linked x) : x.pub.writeError = none ↔ stored x := by
  have r := h.returned
  unfold stored
  cases he : (Storage.writeBlockWithState x.store).exit <;> simp [he] at r ⊢
  · exact r
  · simp [r]

theorem readyIff (x : Step) (h : Linked x) :
    Publication.ready x.pub ↔ stored x ∧
      (race x).current ≠ none ∧ (race x).candidate ≠ none := by
  unfold Publication.ready
  rw [← writeIff x h, ← not_or, ← missing]
  by_cases w : x.pub.writeError = none
  · rw [h.compared w]
    cases x.pub.choiceError <;> simp
  · simp [w]

theorem resultIff (x : Step) (h : Linked x) (pick : Bool) :
    (Publication.ready x.pub ∧ x.pub.selected = pick) ↔
    (stored x ∧ (nodeChoice (race x)).pick = some pick) := by
  unfold Publication.ready
  rw [← writeIff x h]
  by_cases w : x.pub.writeError = none
  · rw [h.compared w]
    cases x.pub.choiceError <;> simp [w]
  · simp [w]

-- Visibility refers only to acknowledged puts. Unique preimage labels
-- correspond to keys collected from a map.
structure Observed (x : Step) : Prop extends Linked x where
  unique : (x.store.block.preimages.map Prod.fst).Nodup
  reads : Storage.visible x.prior x.after (Storage.writeBlockWithState x.store)

theorem writtenWork (x : Step) (h : Observed x) (ok : stored x)
    {p : Nat} (parent : x.store.parentTD = some p) :
    (race x).candidate = some (x.store.block.difficulty + p) :=
  Storage.retainedTD x.store p parent ((Storage.successIff _).mp ok).2.1 h.unique
    x.prior x.after h.reads

def switched (x : Step) := x.store.block.parent = x.pub.current ∨ x.pub.reorgError = none

theorem canonicalWork (x : Step) (h : Observed x) {p a : Nat}
    (parent : x.store.parentTD = some p) (current : (race x).current = some a) :
    Publication.canonical x.pub ↔
    stored x ∧ wins (race x) a (x.store.block.difficulty + p) ∧ switched x := by
  unfold Publication.canonical switched
  rw [h.parent, ← and_assoc, resultIff x h.toLinked, and_assoc]
  by_cases ok : stored x
  · rw [winIff _ current (writtenWork x h ok parent)]
  · simp [ok]

theorem sideWork (x : Step) (h : Observed x) {p a : Nat}
    (parent : x.store.parentTD = some p) (current : (race x).current = some a) :
    Publication.side x.pub ↔
    stored x ∧ ¬wins (race x) a (x.store.block.difficulty + p) := by
  unfold Publication.side
  rw [resultIff x h.toLinked]
  by_cases ok : stored x
  · rw [keepIff _ current (writtenWork x h ok parent)]
  · simp [ok]

-- Here the resolved work comes directly from the retained batch. No
-- separate oracle supplies the candidate's score or selected status.
theorem importHead (c : Import.Candidate) (x : Step) (h : Observed x) {p a : Nat}
    (parent : x.store.parentTD = some p) (current : (race x).current = some a) :
    (∃ r, Import.published c x.pub = some r ∧ r.status = .canonical) ↔
      Import.accepted c ∧ c.setHead = true ∧ stored x ∧
      wins (race x) a (x.store.block.difficulty + p) ∧ switched x := by
  rw [Import.becomesCanonical, canonicalWork x h parent current]

theorem importSide (c : Import.Candidate) (x : Step) (h : Observed x) {p a : Nat}
    (parent : x.store.parentTD = some p) (current : (race x).current = some a) :
    (∃ r, Import.published c x.pub = some r ∧ r.status = .side) ↔
      Import.accepted c ∧ c.setHead = true ∧ stored x ∧
      ¬wins (race x) a (x.store.block.difficulty + p) := by
  rw [Import.becomesSide, sideWork x h parent current]

theorem extendsHead (c : Import.Candidate) (x : Step) (h : Observed x) {p : Nat}
    (parent : x.store.parentTD = some p) (current : (race x).current = some p)
    (direct : x.store.block.parent = x.pub.current) (work : 0 < x.store.block.difficulty) :
    (∃ r, Import.published c x.pub = some r ∧ r.status = .canonical) ↔
      Import.accepted c ∧ c.setHead = true ∧ stored x := by
  rw [importHead c x h parent current]
  have gt : p < x.store.block.difficulty + p := by omega
  simp [wins, gt, switched, direct]

theorem lighterSide (c : Import.Candidate) (x : Step) (h : Observed x) {a p : Nat}
    (parent : x.store.parentTD = some p) (current : (race x).current = some a)
    (less : x.store.block.difficulty + p < a) :
    (∃ r, Import.published c x.pub = some r ∧ r.status = .side) ↔
      Import.accepted c ∧ c.setHead = true ∧ stored x := by
  rw [importSide c x h parent current]
  simp [wins, Nat.not_lt.mpr (Nat.le_of_lt less), Nat.ne_of_gt less]

theorem missingWork (x : Step) (h : Linked x) (ok : stored x)
    (missingTD : (race x).current = none ∨ (race x).candidate = none) :
    ∃ id, Publication.writeBlockAndSetHead x.pub =
      ⟨.non, some (.choice id), Publication.started x.pub⟩ := by
  have w := (writeIff _ h).mpr ok
  have absent := (missing _).mpr missingTD
  rw [h.compared w] at absent
  cases c : x.pub.choiceError with
  | none => simp [c] at absent
  | some e => exact ⟨e, Publication.selectionFailure _ e w c⟩

theorem writeStops (x : Step) (h : Linked x) (stage : Storage.Failure) (id : Nat)
    (fail : (Storage.writeBlockWithState x.store).exit = .error stage id) :
    Publication.writeBlockAndSetHead x.pub =
      ⟨.non, some (.write id), [.store x.pub.block]⟩ := by
  apply Publication.writeFailure
  have out := h.returned
  simpa [fail] using out

theorem switchStops (x : Step) (h : Observed x) {a p id : Nat}
    (parent : x.store.parentTD = some p) (current : (race x).current = some a)
    (ok : stored x) (win : wins (race x) a (x.store.block.difficulty + p))
    (fork : x.store.block.parent ≠ x.pub.current) (fail : x.pub.reorgError = some id) :
    Publication.writeBlockAndSetHead x.pub =
      ⟨.non, some (.reorg id), Publication.started x.pub ++
        [.reorg x.pub.current x.pub.block]⟩ := by
  have picked := (winIff _ current (writtenWork _ h ok parent)).mpr win
  obtain ⟨ready, sel⟩ := (resultIff _ h.toLinked _).mpr ⟨ok, picked⟩
  exact Publication.reorgFailure _ id ready sel (h.parent ▸ fork) fail

end Ghost.Choice
#print axioms Ghost.Choice.writeIff
#print axioms Ghost.Choice.readyIff
#print axioms Ghost.Choice.resultIff
#print axioms Ghost.Choice.writtenWork
#print axioms Ghost.Choice.canonicalWork
#print axioms Ghost.Choice.sideWork
#print axioms Ghost.Choice.importHead
#print axioms Ghost.Choice.importSide
#print axioms Ghost.Choice.extendsHead
#print axioms Ghost.Choice.lighterSide
#print axioms Ghost.Choice.missingWork
#print axioms Ghost.Choice.writeStops
#print axioms Ghost.Choice.switchStops
