import EraRows
import EraSchedule

namespace Ghost.EraArchive
open Ghost.ReceiptImport

def Admissible (xs : Batch) : Prop :=
  validate none 0 (payload xs) = none ∧ ∀ p ∈ payload xs, p.1.key.number ≤ maxHeight

theorem fromFile (file : Nat) (c : Cursor) (rs : List Row)
    (h : checked file 0 c rs) (d : Decoded rs) : Admissible (records rs) :=
  ⟨checkedRows _ _ _ _ h d none 0 (by simp), rowsFit _ _ _ _ h⟩

theorem validatePrefix (ps rest : List Pair) (prev : Option Block) (i j : Nat)
    (valid : validate prev i (ps ++ rest) = none) :
    validate prev j ps = none := by
  induction ps generalizing prev i j with
  | nil => rfl
  | cons p ps ih =>
    rw [List.cons_append, checkedStep] at valid
    exact (checkedStep _ _ _ _).mpr ⟨valid.1, valid.2.1, ih _ _ _ valid.2.2⟩

theorem validateSuffix (ps rest : List Pair) (prev : Option Block) (i : Nat)
    (valid : validate prev i (ps ++ rest) = none) :
    validate none 0 rest = none := by
  induction ps generalizing prev i with
  | nil =>
    cases rest with
    | nil => rfl
    | cons p tail =>
      rw [List.nil_append, checkedStep] at valid
      exact (checkedStep _ _ _ _).mpr
        ⟨⟨valid.1.1, by simp⟩, valid.2.1,
          validatePrefix tail [] _ _ _ (by simpa using valid.2.2)⟩
  | cons p ps ih =>
    rw [List.cons_append, checkedStep] at valid
    exact ih _ _ valid.2.2

theorem interval (xs ys zs : Batch) (h : Admissible (xs ++ ys ++ zs)) : Admissible ys := by
  simp only [Admissible, payload, List.map_append, List.append_assoc] at h
  have tail := validateSuffix _ _ _ _ h.1
  refine ⟨validatePrefix _ _ _ _ _ tail, ?_⟩
  intro p hp
  exact h.2 p (List.mem_append_right _ (List.mem_append_left _ hp))

theorem contiguous (xs b : Batch) (mem : b ∈ batches xs) :
    ∃ before after : Batch, xs = before ++ b ++ after := by
  obtain ⟨left, right, eq⟩ := List.append_of_mem mem
  have h := batchesExact xs
  rw [eq, List.flatten_append, List.flatten_cons, ← List.append_assoc] at h
  exact ⟨_, _, h.symm⟩

theorem batchValid (xs b : Batch) (h : Admissible xs) (mem : b ∈ batches xs) : Admissible b := by
  obtain ⟨left, right, eq⟩ := contiguous xs b mem
  rw [eq] at h
  exact interval _ _ _ h

theorem fileValid (xss : List Batch) (b : Batch)
    (h : ∀ xs ∈ xss, Admissible xs) (mem : b ∈ files xss) : Admissible b := by
  obtain ⟨xs, file, group⟩ := fileBoundaries xss b mem
  exact batchValid _ _ (h _ file) group

theorem fullWidth : maxHeight ≤ cutoff := by decide

theorem entireArchive (xs : Batch) (h : Admissible xs) :
    ancientPart cutoff (payload xs) = payload xs := by
  apply List.filter_eq_self.mpr
  intro p hp
  exact decide_eq_true (Nat.le_trans (h.2 _ hp) fullWidth)

theorem noLive (xs : Batch) (h : Admissible xs) : livePart cutoff (payload xs) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simp [cold, Nat.le_trans (h.2 _ hp) fullWidth]

theorem cutAll (xs : Batch) (h : Admissible xs) :
    splitAtLimit cutoff (payload xs) = xs.length := by
  rw [splitCount _ _ h.1, entireArchive xs h]
  simp [payload]

#print axioms fromFile
#print axioms validatePrefix
#print axioms validateSuffix
#print axioms interval
#print axioms contiguous
#print axioms batchValid
#print axioms fileValid
#print axioms fullWidth
#print axioms entireArchive
#print axioms noLive
#print axioms cutAll

end Ghost.EraArchive
