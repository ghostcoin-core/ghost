import AncestorReplay

namespace Ghost.Ancestors

def memory (blocks : List Block) : UInt64 := blocks.foldl (fun total b => total + b.bytes) 0

def trigger (blocks : List Block) : Bool := heavy blocks.length (memory blocks)

theorem heavyIff (n : Nat) (size : UInt64) :
    heavy n size = true ↔ 2048 ≤ n ∨ 67108864 < size := by
  simp [heavy]

theorem lightIff (n : Nat) (size : UInt64) :
    heavy n size = false ↔ n < 2048 ∧ size ≤ 67108864 := by
  simp [heavy, Nat.not_le]

theorem appendSize (xs : List Block) (b : Block) :
    memory (xs ++ [b]) = memory xs + b.bytes := by
  simp [memory]

theorem sizeExact (xs : List Block) (b : Block) :
    (memory (xs ++ [b])).toNat = ((memory xs).toNat + b.bytes.toNat) % 2 ^ 64 := by
  rw [appendSize, UInt64.toNat_add]

theorem memoryLimitInclusive (n : Nat) (few : n < 2048) :
    heavy n 67108864 = false := (lightIff _ _).mpr ⟨few, UInt64.le_refl _⟩

theorem splitPreservesOrder (pending : List Block) (size : UInt64) (xs : List Block) :
    (splitBatches pending size xs).flatMap Batch.blocks = pending ++ xs := by
  induction xs generalizing pending size with
  | nil => cases pending <;> simp [splitBatches]
  | cons b xs ih =>
    rw [splitBatches]
    split <;> simp [ih]

-- Quiet includes the complete pending buffer. A valid emitted part can
-- cross the bound on its final block only. A partial tail stays quiet.
def Quiet (xs : List Block) : Prop :=
  ∀ n, n ≤ xs.length → trigger (xs.take n) = false

def Valid (part : Batch) : Prop :=
  part.blocks ≠ [] ∧ part.blocks.length ≤ 2048 ∧
    trigger part.blocks = part.heavy ∧
    ∀ n, n < part.blocks.length → trigger (part.blocks.take n) = false

theorem quietEmpty : Quiet [] := by simp [Quiet, trigger, memory, heavy]

theorem quietBound (xs : List Block) (q : Quiet xs) :
    xs.length < 2048 ∧ memory xs ≤ 67108864 := by
  apply (lightIff _ _).mp
  simpa [trigger] using q xs.length (by omega)

theorem quietAppend (xs : List Block) (b : Block) (q : Quiet xs)
    (small : trigger (xs ++ [b]) = false) : Quiet (xs ++ [b]) := by
  intro n h
  by_cases same : n = (xs ++ [b]).length
  · rw [same, List.take_length]; exact small
  · have le : n ≤ xs.length := by simp at h same; omega
    rw [List.take_append_of_le_length le]
    exact q n le

theorem validHeavy (xs : List Block) (b : Block) (q : Quiet xs)
    (full : trigger (xs ++ [b]) = true) : Valid ⟨xs ++ [b], true⟩ := by
  refine ⟨by simp, ?_, full, ?_⟩
  · have bound := (quietBound xs q).1
    simp; omega
  · intro n lt
    have le : n ≤ xs.length := by simp at lt; omega
    rw [List.take_append_of_le_length le]
    exact q n le

theorem validTail (xs : List Block) (q : Quiet xs) (nonempty : 0 < xs.length) :
    Valid ⟨xs, false⟩ := by
  refine ⟨List.ne_nil_of_length_pos nonempty, Nat.le_of_lt (quietBound xs q).1, ?_, ?_⟩
  · simpa using q xs.length (by omega)
  · exact fun n lt => q n (Nat.le_of_lt lt)

theorem validSegments (xs pending : List Block) (q : Quiet pending) :
    ∀ p ∈ splitBatches pending (memory pending) xs, Valid p := by
  induction xs generalizing pending with
  | nil =>
    rw [splitBatches]
    split
    · rename_i h
      simpa using validTail pending q h
    · simp
  | cons b xs ih =>
    rw [splitBatches, ← appendSize]
    split
    · rename_i h
      exact List.forall_mem_cons.mpr ⟨validHeavy _ _ q h, ih [] quietEmpty⟩
    · rename_i h
      exact ih _ (quietAppend _ _ q (by simpa [trigger] using h))

theorem everySegment (xs : List Block) :
    ∀ p ∈ splitBatches [] 0 xs, Valid p := validSegments xs [] quietEmpty

theorem tailIsFinal (xs pending : List Block) (size : UInt64)
    (pre : List Batch) (last : Batch) (rest : List Batch)
    (plan : splitBatches pending size xs = pre ++ last :: rest) (tail : last.heavy = false) :
    rest = [] := by
  induction xs generalizing pending size pre with
  | nil =>
    rw [splitBatches] at plan
    split at plan
    · cases pre <;> simp at plan
      exact plan.2
    · simp at plan
  | cons b xs ih =>
    rw [splitBatches] at plan
    split at plan
    · cases pre with
      | nil =>
        simp at plan
        rw [← plan.1] at tail
        contradiction
      | cons first pre =>
        exact ih _ _ pre (List.cons.inj plan).2
    · exact ih _ _ pre plan

end Ghost.Ancestors

#print axioms Ghost.Ancestors.heavyIff
#print axioms Ghost.Ancestors.lightIff
#print axioms Ghost.Ancestors.appendSize
#print axioms Ghost.Ancestors.sizeExact
#print axioms Ghost.Ancestors.memoryLimitInclusive
#print axioms Ghost.Ancestors.splitPreservesOrder
#print axioms Ghost.Ancestors.quietEmpty
#print axioms Ghost.Ancestors.quietBound
#print axioms Ghost.Ancestors.quietAppend
#print axioms Ghost.Ancestors.validHeavy
#print axioms Ghost.Ancestors.validTail
#print axioms Ghost.Ancestors.validSegments
#print axioms Ghost.Ancestors.everySegment
#print axioms Ghost.Ancestors.tailIsFinal
