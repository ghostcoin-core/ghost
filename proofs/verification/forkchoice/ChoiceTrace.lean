import ChoiceStore

namespace Ghost.Choice

-- An attempted import contributes a score only when the ordinary path
-- actually returns a canonical or side status. Its parent total and the
-- current head's readback are needed only at such comparisons.
structure Attempt where
  input : Import.Candidate
  x : Step
  parentWork : Nat

def challenge (t : Attempt) : Challenge :=
  let block := t.x.store.block
  ⟨⟨block.difficulty + t.parentWork, block.height, block.hash⟩, t.x.retain, t.x.draw⟩

def status (t : Attempt) := (Import.published t.input t.x.pub).map Publication.Outcome.status

def considered (t : Attempt) : Bool :=
  decide (status t = some .canonical ∨ status t = some .side)

def advance (a : Head) (t : Attempt) : Head :=
  if status t = some .canonical then (challenge t).next else a

def advances (a : Head) (ts : List Attempt) : Head := ts.foldl advance a

def candidates (ts : List Attempt) : List Challenge :=
  (ts.filter considered).map challenge

structure Matches (a : Head) (t : Attempt) : Prop where
  linked : Observed t.x
  parent : t.x.store.parentTD = some t.parentWork
  height : t.x.height = a.height
  hash : t.x.pub.current = a.hash
  current : (race t.x).current = some a.work

def consistent : Head → List Attempt → Prop
  | _, [] => True
  | a, t :: ts => (considered t = true → Matches a t) ∧ consistent (advance a t) ts

theorem statusIff (t : Attempt) (s : Publication.Status) :
    status t = some s ↔ ∃ r, Import.published t.input t.x.pub = some r ∧ r.status = s := by
  unfold status
  cases Import.published t.input t.x.pub <;> simp

theorem sameComparison (a : Head) (t : Attempt) (h : Matches a t)
    (written : stored t.x) : compareHead a (challenge t) = race t.x := by
  have ha := h.current
  have hb := writtenWork _ h.linked written h.parent
  simp only [race] at ha hb
  rw [h.height] at ha
  simp only [compareHead, challenge, race, h.height]
  rw [ha, hb]

theorem advanceOne (a : Head) (t : Attempt)
    (matchStep : considered t = true → Matches a t) :
    advance a t = if considered t then winner a (challenge t) else a := by
  unfold advance winner
  by_cases use : considered t = true
  · have h := matchStep use
    rw [if_pos use]
    have compared := use
    unfold considered at compared
    rcases of_decide_eq_true compared with head | side
    · rw [if_pos head]
      obtain ⟨_,_,ok,pick,_⟩ := (importHead t.input _ h.linked h.parent h.current).mp
        ((statusIff t _).mp head)
      rw [sameComparison a t h ok, if_pos ((winIff _ h.current
        (writtenWork _ h.linked ok h.parent)).mpr pick)]
    · have keep : status t ≠ some .canonical := by simp [side]
      obtain ⟨_,_,ok,no⟩ := (importSide t.input _ h.linked h.parent h.current).mp
        ((statusIff t _).mp side)
      rw [if_neg keep, sameComparison a t h ok, if_neg (mt
        (winIff _ h.current (writtenWork _ h.linked ok h.parent)).mp no)]
  · have keep : status t ≠ some .canonical := by
      intro eq
      exact use (by simp [considered,eq])
    rw [if_neg use, if_neg keep]

theorem importedSelection (a : Head) (ts : List Attempt) (h : consistent a ts) :
    advances a ts = select a (candidates ts) := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih =>
    change advances (advance a t) ts = _
    rw [ih _ h.2, advanceOne a t h.1]
    cases c : considered t <;> simp [select, candidates, c]

theorem importedBest (a : Head) (ts : List Attempt) (h : consistent a ts) :
    dominates (advances a ts) a ∧
    ∀ t ∈ ts, considered t = true → dominates (advances a ts) (challenge t).next := by
  rw [importedSelection _ _ h]
  obtain ⟨old, all⟩ := best a (candidates ts)
  refine ⟨old, ?_⟩
  intro t inside use
  exact all _ (List.mem_map_of_mem (f := challenge) (List.mem_filter.mpr ⟨inside,use⟩))

theorem noComparisons (a : Head) (ts : List Attempt)
    (noneTaken : ∀ t ∈ ts, considered t = false) : advances a ts = a := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih =>
    have keep : status t ≠ some .canonical := by
      intro head
      have used := noneTaken t (by simp)
      simp [considered, head] at used
    change advances (advance a t) ts = _
    simp only [advance, if_neg keep]
    exact ih a (fun u inside => noneTaken _ (List.mem_cons_of_mem t inside))

end Ghost.Choice

#print axioms Ghost.Choice.statusIff
#print axioms Ghost.Choice.sameComparison
#print axioms Ghost.Choice.advanceOne
#print axioms Ghost.Choice.importedSelection
#print axioms Ghost.Choice.importedBest
#print axioms Ghost.Choice.noComparisons
