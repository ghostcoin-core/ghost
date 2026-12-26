import PageRanges

namespace Ghost.SnapshotPages

-- The requested prefix contains only complete pages. Its exclusive end
-- is a count, while every requested page number is a uint32 key suffix.
theorem rootBounds (count : Nat) (cap : count ≤ maxNotes) :
    fullRoots count ≤ pageCount count ∧ pageCount count ≤ fullRoots count + 1 ∧
    pageCount count ≤ 1048576 ∧ count + pageLeaves < 2^64 := by
  unfold fullRoots pageCount pageLeaves maxNotes at *
  omega

theorem storedPage (count i : Nat) :
    i < fullRoots count ↔ occupied i count = pageLeaves := by
  rw [fullPage]
  unfold fullRoots pageLeaves
  omega

theorem rootStep (first size : Nat) (more : first < size) :
    first < rootEnd first size ∧ rootEnd first size ≤ size ∧
      rootEnd first size - first ≤ 4096 := by
  unfold rootEnd rootLimit
  omega

-- Fuel bounds the number of nonempty iterator acquisitions.
def rootPlan : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => []
  | fuel+1, first, size =>
    if first < size then
      let stop := rootEnd first size
      List.range' first (stop-first) :: rootPlan fuel stop size
    else []

theorem rootPlanCover (fuel first size : Nat) (enough : size-first ≤ fuel) :
    (rootPlan fuel first size).flatten = List.range' first (size-first) := by
  induction fuel generalizing first with
  | zero =>
    have empty : size-first = 0 := by omega
    simp [rootPlan,empty]
  | succ fuel ih =>
    by_cases more : first < size
    · have h := rootStep first size more
      have glue := List.range'_append_1 (s := first) (m := rootEnd first size - first)
        (n := size - rootEnd first size)
      rw [show first+(rootEnd first size-first) = rootEnd first size by omega,
          show rootEnd first size-first + (size-rootEnd first size) = size-first by omega] at glue
      simpa [rootPlan,more,ih _ (by omega : size-rootEnd first size ≤ fuel)] using glue
    · have empty : size-first = 0 := by omega
      simp [rootPlan,more,empty]

theorem rootBatchSize (fuel first size : Nat) :
    ∀ batch ∈ rootPlan fuel first size, 0 < batch.length ∧ batch.length ≤ 4096 := by
  induction fuel generalizing first with
  | zero => simp [rootPlan]
  | succ fuel ih =>
    by_cases more : first < size
    · have h := rootStep first size more
      simp only [rootPlan,more,if_true,List.mem_cons]
      intro batch hit
      rcases hit with rfl | rest
      · rw [List.length_range']
        omega
      · exact ih _ _ rest
    · simp [rootPlan,more]

def rootWindows (count : Nat) := rootPlan (fullRoots count) 0 (fullRoots count)
def rootTail (count : Nat) := List.range' (fullRoots count) (pageCount count - fullRoots count)

theorem rootPrefix (count : Nat) :
    (rootWindows count).flatten = List.range (fullRoots count) := by
  rw [rootWindows,rootPlanCover _ _ _ (by omega),List.range_eq_range',Nat.sub_zero]

theorem rootCoverage (count : Nat) :
    (rootWindows count).flatten ++ rootTail count = List.range (pageCount count) := by
  have le : fullRoots count ≤ pageCount count := by unfold fullRoots pageCount pageLeaves; omega
  rw [rootPrefix,rootTail,List.range_eq_range',List.range_eq_range']
  have glue := List.range'_append_1 (s := 0) (m := fullRoots count)
    (n := pageCount count - fullRoots count)
  simpa [Nat.add_sub_of_le le] using glue

theorem rootPosition (count : Nat) (cap : count ≤ maxNotes) (batch : List Nat)
    (part : batch ∈ rootWindows count) (p : Nat) (hit : p ∈ batch) :
    p < 2^32 ∧ occupied p count = pageLeaves := by
  have small := rootBounds count cap
  have mem : p ∈ (rootWindows count).flatten := List.mem_flatten.mpr ⟨batch,part,hit⟩
  rw [rootPrefix,List.mem_range] at mem
  exact ⟨by omega, (storedPage _ _).mp mem⟩

theorem tailIsPartial (count p : Nat) (hit : p ∈ rootTail count) :
    p = fullRoots count ∧ occupied p count = count % pageLeaves ∧ 0 < occupied p count ∧
    occupied p count < pageLeaves := by
  obtain ⟨i,hi,eq⟩ := List.mem_range'.mp hit
  unfold fullRoots pageCount pageLeaves at hi
  unfold fullRoots pageLeaves at eq
  dsimp [fullRoots, occupied, pageLeaves]
  split <;> omega

#print axioms rootBounds
#print axioms storedPage
#print axioms rootStep
#print axioms rootPlanCover
#print axioms rootBatchSize
#print axioms rootPrefix
#print axioms rootCoverage
#print axioms rootPosition
#print axioms tailIsPartial

end Ghost.SnapshotPages
