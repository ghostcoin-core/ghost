import ProcessorPairing

namespace Ghost.Processor
open Ghost.TxGate

-- Once a root is installed, its unread count equals the number of
-- binding transactions in the unprocessed suffix. Their values can
-- still fail when they are recomputed against the state at execution.
def aligned (c : Cursor) (xs : List Tx) : Prop :=
  match c with
  | .empty => True
  | .loaded bs n => bs.length = n + (reconstructed xs).length

theorem preserveCount (b : Block) (c d : Cursor) (t : Tx) (xs : List Tx)
    (before : aligned c (t :: xs)) (ok : step b c t xs = some d) :
    aligned d xs := by
  have move := ((stepPasses b c d t xs).mp ok).2.2
  unfold transition at move
  split at move
  · cases c with
    | empty =>
      obtain ⟨_, scan, rfl⟩ := (installExact _ _ _).mp move
      rw [scanExact] at scan
      split at scan
      · cases scan
      · simp [aligned, Option.some.inj scan]
    | loaded => simp [nodeInstall] at move
  · split at move
    · rename_i bind
      cases c with
      | empty => cases move
      | loaded bs n =>
        obtain ⟨_, rfl⟩ := (consumeExact _ _ _ _).mp move
        simp [aligned, reconstructed, bind] at before
        simp [aligned]
        omega
    · rename_i other
      cases move
      cases c <;> simp_all [aligned, reconstructed]

theorem alignedFinish (b : Block) (c : Cursor) (i : Nat) (a : Output) (xs : List Tx)
    (h : aligned c xs) : (loop b c i a xs).failure ≠ some .unfinished := by
  induction xs generalizing c i a with
  | nil =>
    have ready : nodeReady c = true := by
      cases c with
      | empty => rfl
      | loaded bs n =>
        simp [aligned, reconstructed] at h
        simp [nodeReady, h]
    simp [loop, nodeComplete, ready]
    split <;> simp
  | cons t xs ih =>
    rw [loop]
    cases ht : step b c t xs with
    | none => simp [visit]
    | some d => exact ih d (i + 1) (nodeAppend a t) (preserveCount _ _ _ _ _ h ht)

-- The end check remains meaningful for arbitrary incoming cursors. With
-- the actual initial cursor a count error is caught earlier at the root.
theorem finishCountExact (b : Block) (xs : List Tx) :
    (process b xs).failure ≠ some .unfinished :=
  alignedFinish b .empty 0 {} xs trivial

theorem withdrawalBoundary (b : Block) (c : Cursor) (i : Nat) (a : Output) (xs : List Tx) :
    (loop b c i a xs).failure = some .withdrawals ↔
      ¬withdrawalsAllowed b ∧
      (loop { b with withdrawals := 0 } c i a xs).failure = none := by
  induction xs generalizing c i a with
  | nil =>
    cases ready : nodeReady c <;> cases ht : b.byTime <;> cases hh : b.byHeight <;>
      simp [loop, nodeComplete, withdrawalsAllowed, ready, ht, hh]
    split <;> simp <;> omega
  | cons t xs ih =>
    have same : step { b with withdrawals := 0 } c t xs = step b c t xs := rfl
    rw [loop, loop, same]
    cases step b c t xs with
    | none => simp [visit]
    | some d => exact ih d (i + 1) (nodeAppend a t)

theorem withdrawalsLast (b : Block) (xs : List Tx) :
    (process b xs).failure = some .withdrawals ↔
      ¬withdrawalsAllowed b ∧ guards b xs ∧ paired xs := by
  rw [process, withdrawalBoundary]
  have gate := processIff { b with withdrawals := 0 } xs
  have active : withdrawalsAllowed { b with withdrawals := 0 } := Or.inl rfl
  simp only [process, active, true_and] at gate
  rw [gate]
  rfl

theorem transactionFailureIff (b : Block) (xs : List Tx) :
    (∃ i, (process b xs).failure = some (.transaction i)) ↔
      ¬(guards b xs ∧ paired xs) := by
  constructor
  · rintro ⟨i, failed⟩ valid
    by_cases w : withdrawalsAllowed b
    · have ok := (processIff _ _).mpr ⟨w, valid⟩
      rw [failed] at ok
      cases ok
    · have refused := (withdrawalsLast _ _).mpr ⟨w, valid⟩
      rw [failed] at refused
      cases refused
  · intro refused
    cases result : (process b xs).failure with
    | none => exact False.elim (refused ((processIff _ _).mp result).2)
    | some err =>
      cases err with
      | unfinished => exact False.elim (finishCountExact b xs result)
      | withdrawals => exact False.elim (refused ((withdrawalsLast _ _).mp result).2)
      | transaction i => exact ⟨i, rfl⟩

end Ghost.Processor

#print axioms Ghost.Processor.preserveCount
#print axioms Ghost.Processor.alignedFinish
#print axioms Ghost.Processor.finishCountExact
#print axioms Ghost.Processor.withdrawalBoundary
#print axioms Ghost.Processor.withdrawalsLast
#print axioms Ghost.Processor.transactionFailureIff
