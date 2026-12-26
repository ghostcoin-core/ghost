import FrozenComplete

namespace Ghost.FrozenRange

/-- On the old path a boundary or a budget stop flushed only a nonempty
pending run. Exhaustion of the range always attempted the final read. -/
def pending (p : Chunk) (rest : List Chunk) : List Chunk :=
  if width p = 0 then rest else p :: rest

def streaming (budget index used : Nat) (p : Chunk) : List Chunk → List Chunk
  | [] => [p]
  | x :: xs =>
    if diskFull budget used then [p]
    else if diskStop index budget used (width x) then pending p []
    else if x.file = p.file then
      streaming budget (index+1) (used + width x) (joined p x) xs
    else pending p (streaming budget (index+1) (used + width x) x xs)

def previousSpans (budget : Nat) : List Chunk → List Chunk
  | [] => []
  | x :: xs => streaming budget 1 (width x) x xs

theorem emit_earlier (index entries : Nat) (p : Chunk) (rest : List Chunk)
    (more : index < entries - 1) :
    emit entries index p rest = pending p rest := by
  simp [emit, pending, skipSpan, more]

theorem disk_step (budget index used : Nat) (x : Chunk) (xs : List Chunk)
    (take : diskStop index budget used (width x) = false) :
    diskPlan width budget index used (x :: xs) =
      x :: diskPlan width budget (index+1) (used+width x) xs := by
  have same : decodedStop index budget used (width x) = false := take
  rw [same_cut, decodedPlan, same, same_cut]
  rfl

/-- For an accepted prefix the index points to the first unprocessed
pair. The two scans have the same pending span, even when it is empty. -/
theorem same_pending (budget index used : Nat) (p : Chunk) (xs : List Chunk)
    (positive : 0 < index) (early : diskFull budget used = true → 0 < width p) :
    let tail := diskPlan width budget index used xs
    gather (index + xs.length + 1) (index + tail.length) index p tail =
      streaming budget index used p xs := by
  induction xs generalizing index used p with
  | nil => simp [diskPlan, gather, emit, skipSpan, streaming]
  | cons x xs ih =>
    dsimp only
    have more : index < index + (x::xs).length + 1 - 1 := by simp
    cases stop : diskStop index budget used (width x) with
    | true =>
      rw [diskPlan, if_pos stop, gather, emit_earlier _ _ _ _ more, streaming]
      by_cases full : diskFull budget used = true
      · rw [if_pos full]
        simp [pending, Nat.ne_of_gt (early full)]
      · simp [full, stop]
    | false =>
      have enough : diskFull budget used = false ∧
          diskFull budget (used + width x) = false := by
        simp [diskFull, diskStop] at stop ⊢
        omega
      rw [disk_step _ _ _ _ _ stop, gather, streaming]
      let tail := diskPlan width budget (index+1) (used+width x) xs
      have span : extendSpan index (index + (x::tail).length) x.file p.file =
          decide (x.file = p.file) := by simp [extendSpan]
      have len (ys : List Chunk) : index + (x::ys).length = index+1 + ys.length := by
        rw [List.length_cons]
        omega
      have go (z : Chunk) := ih (index+1) (used+width x) z (by omega)
        (by intro eq; rw [enough.2] at eq; contradiction)
      dsimp only at go
      rw [span, enough.1, stop]
      by_cases same : x.file = p.file
      · simp only [same, decide_true, Bool.false_eq_true, if_false, if_true, len]
        exact go (joined p x)
      · rw [if_neg (by simpa using same), emit_earlier _ _ _ _ more]
        simp only [Bool.false_eq_true, if_false, same, len]
        rw [go]

theorem identical_spans (budget : Nat) (xs : List Chunk) :
    spans (xs.length+1) (diskPlan width budget 0 0 xs) = previousSpans budget xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [disk_step _ _ _ _ _ (by simp [diskStop]), previousSpans]
    have proof := same_pending budget 1 (width x) x xs (by decide)
      (by simp [diskFull]; omega)
    simpa [spans, Nat.add_comm 1] using proof

theorem same_read_trace (read : Chunk → Result Bytes) (budget : Nat) (xs : List Chunk) :
    checked read (spans (xs.length+1) (diskPlan width budget 0 0 xs)) =
      checked read (previousSpans budget xs) := by
  rw [identical_spans]

end Ghost.FrozenRange
