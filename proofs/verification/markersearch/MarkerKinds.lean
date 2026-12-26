import MarkerCommit

namespace Ghost.MarkerSearch
open Ghost.Quota

theorem kindRange (kind : Nat) (marker : recordMarker kind = true) :
    kind < kinds ∧ (kind = 2 ∨ kind = 3) := by
  simp only [recordMarker,decide_eq_true_eq] at marker
  unfold kinds
  omega

-- The exclusive upper bound is a uint64. It may be one past the
-- largest uint32 even though every actually stored position fits.
theorem allPositions (cap n : Nat) (s : Address) (width : cap ≤ capacity)
    (pos : s.position < cap) (idx : s.index ≤ maxHeight) :
    ∀ entry ∈ placements cap s n, entry.index ≤ maxHeight ∧
      entry.position ≤ maxPosition ∧ entry.position+1 ≤ cap ∧ entry.position+1 ≤ maxHeight := by
  induction n generalizing s with
  | zero => simp [placements]
  | succ n ih =>
    obtain ⟨atMost,valid,_⟩ := nextWithin cap s width pos idx
    intro entry mem
    rw [placements,List.mem_cons] at mem
    rcases mem with rfl | later
    · have lim : capacity = maxPosition+1 ∧ capacity < maxHeight := by decide
      omega
    · exact ih _ valid atMost _ later

theorem fullPosition :
    stage (start 0 maxPosition) 0 maxPosition = ⟨0,maxPosition,capacity⟩ ∧
    next capacity ⟨0,maxPosition⟩ = ⟨1,0⟩ := by decide

def setKind {α : Type} (xs : Nat → α) (k : Nat) (x : α) : Nat → α :=
  fun j => if j = k then x else xs j

theorem otherKind {α : Type} (xs : Nat → α) (k j : Nat) (x : α) (different : j ≠ k) :
    setKind xs k x j = xs j := by simp [setKind,different]

def sound (stores : Nat → Lists) (hints : Nat → Hint) (fuel cap : Nat) :=
  ∀ k, recordMarker k = true → typedLists (stores k) ∧ Ready (hints k) (stores k) fuel cap

theorem emptyHints (stores : Nat → Lists) (fuel cap : Nat)
    (well : ∀ k, recordMarker k = true → typedLists (stores k)) :
    sound stores (fun _ => cold) fuel cap :=
  fun k ok => ⟨well k ok,coldReady _ _ _⟩

-- Updating one kind does not require assuming that the other kind
-- has the same number of markers or the same rollover pattern.
theorem commitKind (stores : Nat → Lists) (hints : Nat → Hint) (fuel cap k number n : Nat)
    (s : Address) (width : number ≤ maxHeight) (ok : sound stores hints fuel cap)
    (marker : recordMarker k = true) (found : nextFree (hints k) (stores k) fuel cap = .slot s) :
    let rows := placements cap s (n+1)
    sound (setKind stores k (applied (stores k) number rows))
      (setKind hints k (remember s rows)) fuel cap := by
  obtain ⟨word,valid⟩ := ok k marker
  dsimp only
  intro j active
  by_cases same : j = k
  · subst j
    simp only [setKind,ite_true]
    exact ⟨typedWrites _ _ _ word width,committed _ _ _ _ _ _ _ word valid found⟩
  · rw [otherKind _ _ _ _ same,otherKind _ _ _ _ same]
    exact ok j active

#print axioms kindRange
#print axioms allPositions
#print axioms fullPosition
#print axioms otherKind
#print axioms emptyHints
#print axioms commitKind

end Ghost.MarkerSearch
