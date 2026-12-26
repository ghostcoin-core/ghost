import SearchRows

namespace Ghost.Writes.Search
open Ghost.Writes.IndexSlots

def sample : Tree :=
  .branch 2 1
    (.branch 1 2 (.leaf ⟨0,0⟩)
      (.branch 3 4 (.leaf ⟨1,32 <<< 248⟩) (.leaf ⟨3,40 <<< 248⟩)))
    (.branch 4 7 (.leaf ⟨2,80 <<< 248⟩) (.leaf ⟨4,81 <<< 248⟩))

theorem aligned {l r : Tree} {i : Nat}
    (h : ∀ a, contains a l → ∀ b, contains b r → high a.key i = high b.key i) :
    ∀ a b, contains a l → contains b r → high a.key i = high b.key i :=
  fun a b ha hb => h a ha b hb

theorem exampleTree : Sound 0 sample := by
  unfold sample
  repeat' first | apply Sound.branch | apply Sound.leaf
  all_goals first | decide | apply aligned | skip
  all_goals simp [contains, or_imp, forall_and]
  all_goals decide

theorem recordedWords :
    (graph start sample ++ keys sample).all (fun e => observed e.1 == e.2) = true := by decide

theorem exampleView : Loaded observed observedLimit start sample := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro e mem
    exact beq_iff_eq.mp (List.all_eq_true.mp recordedWords e (List.mem_append_left _ mem))
  · intro p mem
    have eq := List.all_eq_true.mp recordedWords _ (List.mem_append_right _ (keyNamed mem))
    refine ⟨?_, beq_iff_eq.mp eq⟩
    simp only [sample, contains] at mem
    rcases mem with ((rfl | rfl | rfl) | rfl | rfl) <;> decide
  · intro id field mem
    simp [names, sample, inside] at mem
    unfold observedLimit
    omega

def agrees (trial : Nat × Nat × Option Prepared) : Bool :=
  decide (belowWords observed observedLimit trial.1 = some trial.2.1 ∧
    lowWords observed observedLimit trial.1 = trial.2.2)

set_option maxHeartbeats 1500000 in
theorem recordedSearch : observedCases.length = 12 ∧ observedCases.all agrees = true := by
  decide

set_option maxHeartbeats 1500000 in
theorem recordedLow {q pos expected} (mem : (q,pos,expected) ∈ observedCases) :
    belowWords observed observedLimit q = some pos ∧ lowWords observed observedLimit q = expected := by
  have checked := List.all_eq_true.mp recordedSearch.2 _ mem
  exact of_decide_eq_true checked

theorem changesRoot : lowWords observed observedLimit (255 <<< 248) =
    some ⟨4,0,.indexRoot,5⟩ := by decide

theorem changesSubtree : lowWords observed observedLimit (48 <<< 248) =
    some ⟨3,3,.branch 1 2,7⟩ := by decide

theorem reachesDuplicate :
    lowWords observed observedLimit (80 <<< 248) = none ∧
    belowWords observed observedLimit (80 <<< 248) = some 3 := by decide

#print axioms aligned
#print axioms exampleTree
#print axioms recordedWords
#print axioms exampleView
#print axioms recordedSearch
#print axioms recordedLow
#print axioms changesRoot
#print axioms changesSubtree
#print axioms reachesDuplicate

end Ghost.Writes.Search
