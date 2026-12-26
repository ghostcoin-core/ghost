import CallbackStorage

namespace Ghost.HistoryCallback
open Ghost.ReceiptFields

-- In a stored receipt each of the three encoded fields occupies at
-- least one byte. The list prefix contributes at least one more.
structure Lengths where
  prefixBytes : Nat
  tagBytes : Nat
  totalBytes : Nat
  logsBytes : Nat

def bytesOf (x : Lengths) := x.prefixBytes + x.tagBytes + x.totalBytes + x.logsBytes
def encoded (x : Lengths) :=
  0 < x.prefixBytes ∧ 0 < x.tagBytes ∧ 0 < x.totalBytes ∧ 0 < x.logsBytes

theorem minimum (xs : List Lengths) (ok : ∀ x ∈ xs, encoded x) :
    4 * xs.length ≤ (xs.map bytesOf).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    have head := ok.1
    have tail := ih ok.2
    unfold encoded at head
    simp only [List.length_cons,List.map_cons,List.sum_cons,bytesOf]
    omega

theorem eligible (xs : List Lengths) (total : Nat) (nonempty : xs ≠ [])
    (ok : ∀ x ∈ xs, encoded x) (bound : (xs.map bytesOf).sum ≤ total) :
    attempt xs.length total = true := by
  have n := minimum xs ok
  have pos : 0 < xs.length := by cases xs <;> simp_all
  simp only [attempt,decide_eq_true_eq]
  omega

theorem roomFits (count bytes limit : Nat) (attempted : attempt count bytes = true)
    (word : bytes ≤ limit) : capacity count ≤ bytes ∧ capacity count ≤ limit := by
  simp only [attempt,decide_eq_true_eq] at attempted
  unfold capacity
  omega

-- The RLP slice decoder checks for growth before asking for each
-- element, including the final probe that observes the list end.
theorem noGrowth (count : Nat) :
    ∀ i ∈ List.range (count+1), grows i (capacity count) = false := by
  intro i pos
  simp only [List.mem_range] at pos
  simp [grows,capacity,pos]

theorem lastProbe (count : Nat) :
    grows count count = true ∧ grows count (capacity count) = false := by
  simp [grows,capacity]

theorem skipBlooms (bloom : Bloom) (count bytes : Nat) (xs : List Stored)
    (ok : ∀ x ∈ xs, validTag x.tag) (fit : attempt count bytes = true) :
    ∃ rows, forHistory bloom count ⟨bytes,some xs⟩ = ⟨some rows,false⟩ ∧
      rows.length = xs.length ∧ ∀ r ∈ rows, r.bloom = none := by
  have valid := (unpackIff xs).mpr ok
  cases stored : unpack xs with
  | none => simp [stored] at valid
  | some rs =>
    have exactRun := guarded bloom count ⟨bytes,some xs⟩ rs stored fit
    refine ⟨_,exactRun,?_,?_⟩
    · rw [List.length_map,(unpackOk stored).2.2.2]
    · intro r mem
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      rfl

#print axioms minimum
#print axioms eligible
#print axioms roomFits
#print axioms noGrowth
#print axioms lastProbe
#print axioms skipBlooms

end Ghost.HistoryCallback
