import TailLayout

namespace Ghost.TailRead
open Ghost.SnapshotPages Ghost.HistoryFrame

theorem constants :
    pageWidth = pageLeaves ∧ threshold = scanThreshold ∧ tagWidth = tagBytes ∧
    positionLimit = maxNotes ∧ lastTree+1 = 256^8 := by decide

theorem pageAligned (levels : Nat) (pageable : pageLevels ≤ levels) :
    (2^levels) % pageWidth = 0 := by
  obtain ⟨extra,shift⟩ := Nat.exists_eq_add_of_le pageable
  rw [shift,Nat.pow_add]
  exact Nat.mul_mod_right _ _

theorem route (n : Nat) (disk : Bool) :
    useScan n disk = true ↔ 8 ≤ n ∧ disk = true :=
  scanRoute n disk

theorem extraBound (s : Slot) (lim j : Nat) (xs : List Slot) (ok : j ≤ lim) :
    additional s lim j xs ≤ xs.length ∧ j + additional s lim j xs ≤ lim := by
  induction xs generalizing j with
  | nil => simpa [additional]
  | cons x xs ih =>
    rw [additional]
    split
    · next hit =>
      have tail := ih (j+1) hit.1
      simp only [List.length_cons]
      omega
    · omega

theorem runBound (s : Slot) (xs : List Slot) :
    0 < runSize s xs ∧ runSize s xs ≤ xs.length+1 ∧
      s.position % pageWidth + runSize s xs ≤ pageWidth := by
  have rem := Nat.mod_lt s.position (show 0 < pageWidth by decide)
  have ok : 1 ≤ slotLimit s (xs.length+1) := by unfold slotLimit; omega
  have h := extraBound s _ _ xs ok
  unfold runSize slotLimit at *
  omega

def series (s : Slot) (j : Nat) : Nat → List Slot
  | 0 => []
  | n+1 => consecutive s j :: series s (j+1) n

theorem seriesLength (s : Slot) (j n : Nat) : (series s j n).length = n := by
  induction n generalizing j <;> simp [series, *]

theorem extraPrefix (s : Slot) (lim j : Nat) (xs : List Slot) :
    xs.take (additional s lim j xs) = series s j (additional s lim j xs) := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    simp only [additional]
    split
    · next hit => simp [series,hit.2,ih]
    · rfl

theorem runPrefix (s : Slot) (xs : List Slot) :
    (s::xs).take (runSize s xs) = series s 0 (runSize s xs) := by
  simp only [runSize, List.take_succ_cons, series, extraPrefix]
  rfl

theorem splitRun (s : Slot) (xs : List Slot) :
    series s 0 (runSize s xs) ++ (s::xs).drop (runSize s xs) = s::xs := by
  rw [← runPrefix, List.take_append_drop]

theorem shorter (s : Slot) (xs : List Slot) :
    ((s::xs).drop (runSize s xs)).length < (s::xs).length := by
  have := (runBound s xs).1
  simp only [List.length_drop,List.length_cons]
  omega

-- The loop stops exactly at the first gap or at a slice/page bound.
theorem firstGap (s : Slot) (lim j : Nat) (xs : List Slot)
    (room : j + additional s lim j xs < lim)
    (left : additional s lim j xs < xs.length) :
    xs[additional s lim j xs] ≠ consecutive s (j + additional s lim j xs) := by
  induction xs generalizing j with
  | nil => simp at left
  | cons x xs ih =>
    by_cases hit : j < lim ∧ x = consecutive s j
    · simp only [additional,if_pos hit,List.length_cons] at room left ⊢
      have h := ih (j+1) (by omega) (by omega)
      rw [List.getElem_cons_succ,← Nat.add_assoc,Nat.add_right_comm]
      exact h
    · simp only [additional,if_neg hit,Nat.add_zero,List.getElem_cons_zero] at room ⊢
      exact fun eq => hit ⟨room,eq⟩

theorem maximalRun (s : Slot) (xs : List Slot)
    (room : runSize s xs < slotLimit s (xs.length+1)) :
    (s::xs)[runSize s xs]? ≠ some (consecutive s (runSize s xs)) := by
  have len : slotLimit s (xs.length+1) ≤ xs.length+1 := Nat.min_le_left _ _
  unfold runSize at *
  have bad := firstGap s (slotLimit s (xs.length+1)) 1 xs (by omega) (by omega)
  rw [List.getElem?_cons_succ,List.getElem?_eq_getElem (by omega)]
  rw [Nat.add_comm 1] at bad
  simpa using bad

-- An aligned bound greater than the first position is never crossed.
theorem alignedEnd (s : Slot) (xs : List Slot) (bound : Nat)
    (before : s.position < bound) (aligned : bound % pageWidth = 0) :
    s.position + runSize s xs ≤ bound := by
  have room := (runBound s xs).2.2
  unfold pageWidth at *
  omega

theorem exactPosition (s : Slot) (xs : List Slot) (j : Nat) (fits : Fits s)
    (within : j < runSize s xs) :
    Fits (consecutive s j) ∧ (s.position+j) % positionLimit = s.position+j := by
  have last := alignedEnd s xs (256^4) fits.2.2 (by decide)
  have less : s.position+j < 256^4 := by omega
  exact ⟨⟨fits.1,fits.2.1,less⟩,Nat.mod_eq_of_lt less⟩

theorem samePage (s : Slot) (xs : List Slot) (j : Nat) (within : j < runSize s xs) :
    pageOf (s.position+j) = pageOf s.position := by
  have room := (runBound s xs).2.2
  unfold pageOf pageWidth at *
  omega

theorem noEarlyBoundary (s : Slot) (xs : List Slot) (j : Nat) (later : j+1 < runSize s xs) :
    checksPage (s.position+j+1) = false := by
  have room := (runBound s xs).2.2
  simp only [checksPage,decide_eq_false_iff_not]
  unfold pageWidth at *
  omega

#print axioms constants
#print axioms pageAligned
#print axioms route
#print axioms extraBound
#print axioms runBound
#print axioms seriesLength
#print axioms extraPrefix
#print axioms runPrefix
#print axioms splitRun
#print axioms shorter
#print axioms firstGap
#print axioms maximalRun
#print axioms alignedEnd
#print axioms exactPosition
#print axioms samePage
#print axioms noEarlyBoundary

end Ghost.TailRead
