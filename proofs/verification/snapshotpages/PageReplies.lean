import PagePartition

namespace Ghost.SnapshotPages

theorem previousInRange (fuel n start p : Nat) (hit : p ∈ oldLoop fuel n start) : p < n := by
  induction fuel generalizing start with
  | zero => simp [oldLoop] at hit
  | succ fuel ih =>
    rw [oldLoop] at hit
    split at hit
    · rcases List.mem_append.mp hit with h | h
      · obtain ⟨i, live, atPage⟩ := List.mem_range'.mp h
        unfold width at *
        omega
      · exact ih _ h
    · simp at hit

-- Positions in the diagnostic trace are relative to the requested set.
-- Both count and metadata failures surface as ErrTreeHistory in Go.
inductive PageFailure | history | size | entry (offset : Nat)
  deriving DecidableEq, Repr

def firstBad (k tree start : Nat) : Nat → List Reply → Option Nat
  | _, [] => none
  | i, r :: rest =>
    if pageOK k tree start i r then firstBad k tree start (i+1) rest else some i

def checkBatch (k tree : Nat) (q : Request) : Option (List Reply) → Option PageFailure
  | none => some .history
  | some set =>
    if set.length ≠ q.size then some .size
    else (firstBad k tree q.first 0 set).map PageFailure.entry

theorem completeReplies (k tree start offset : Nat) (rows : List Reply) :
    firstBad k tree start offset rows = none ↔
      ∀ i r, rows[i]? = some r → pageOK k tree start (offset + i) r = true := by
  induction rows generalizing offset with
  | nil => simp [firstBad]
  | cons x xs ih =>
    rw [firstBad]
    split
    · rename_i good
      rw [ih]
      constructor
      · intro tail i r atIndex
        cases i with
        | zero =>
          have eq : x = r := by simpa using atIndex
          exact eq ▸ good
        | succ j =>
          rw [show offset + (j+1) = offset+1+j by omega]
          exact tail j r (by simpa using atIndex)
      · intro allRows i r atIndex
        rw [show offset+1+i = offset+(i+1) by omega]
        exact allRows (i+1) r (by simpa using atIndex)
    · rename_i bad
      constructor
      · intro h
        contradiction
      · intro allRows
        exact False.elim (bad (allRows 0 x rfl))

theorem batchAccepted (k tree : Nat) (q : Request) (rows : List Reply) :
    checkBatch k tree q (some rows) = none ↔
      rows.length = q.size ∧
      ∀ i r, rows[i]? = some r → pageOK k tree q.first i r = true := by
  by_cases size : rows.length = q.size
  · simp [checkBatch, size, completeReplies]
  · simp [checkBatch, size]

theorem historyFailure (k tree : Nat) (q : Request) :
    checkBatch k tree q none = some .history := rfl

theorem shapeFirst (k tree : Nat) (q : Request) (rows : List Reply) (bad : rows.length ≠ q.size) :
    checkBatch k tree q (some rows) = some .size := by
  simp [checkBatch, bad]

theorem firstFailure (k tree start offset : Nat) (pre post : List Reply) (bad : Reply)
    (valid : firstBad k tree start offset pre = none)
    (wrong : pageOK k tree start (offset + pre.length) bad = false) :
    firstBad k tree start offset (pre ++ bad :: post) = some (offset + pre.length) := by
  induction pre generalizing offset with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at wrong
    simp [firstBad, wrong]
  | cons x xs ih =>
    rw [firstBad] at valid
    split at valid
    · rename_i good
      rw [List.cons_append, firstBad, if_pos good, List.length_cons,
          show offset + (xs.length + 1) = offset + 1 + xs.length by omega]
      apply ih (offset+1) valid
      rw [List.length_cons, show offset + (xs.length + 1) = offset + 1 + xs.length by omega] at wrong
      exact wrong
    · contradiction

#print axioms previousInRange
#print axioms completeReplies
#print axioms batchAccepted
#print axioms historyFailure
#print axioms shapeFirst
#print axioms firstFailure

end Ghost.SnapshotPages
