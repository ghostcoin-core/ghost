import PublicationTypes

namespace Ghost.Publication

def contents : Message → List Nat
  | .logs entries | .removed entries => entries
  | _ => []

def displaced : Message → Option Nat
  | .side b => some b
  | _ => none

theorem batchContents (p : Phase) (logs : List Nat) : contents (batch p logs) = logs := by
  cases p <;> rfl

theorem blockContents (p : Phase) (b : Nat) :
    (notifyBlock p b).flatMap contents = [] := by
  cases p <;> rfl

-- Batching preserves every log and its order, including repeated entries
-- and a single block larger than the nominal limit.
theorem logsInOrder (limit : Nat) (p : Phase) (pending : List Nat) (blocks : List Segment) :
    (notify limit p pending blocks).flatMap contents = pending ++ blocks.flatMap Segment.logs := by
  induction blocks generalizing pending with
  | nil => cases pending <;> simp [notify, batchContents]
  | cons x xs ih =>
    simp only [notify, List.flatMap_append, blockContents, List.nil_append]
    split <;> simp [batchContents, ih, List.append_assoc]

theorem droppedOrder (limit : Nat) (pending : List Nat) (blocks : List Segment) :
    (notify limit .dropped pending blocks).filterMap displaced = blocks.map Segment.block := by
  induction blocks generalizing pending with
  | nil => cases pending <;> simp [notify, batch, displaced]
  | cons x xs ih =>
    simp only [notify]
    split <;> simp [notifyBlock, batch, displaced, ih]

theorem noReplaySide (limit : Nat) (pending : List Nat) (blocks : List Segment) :
    (notify limit .replayed pending blocks).filterMap displaced = [] := by
  induction blocks generalizing pending with
  | nil => cases pending <;> simp [notify, batch, displaced]
  | cons x xs ih =>
    simp only [notify]
    split <;> simp [notifyBlock, batch, displaced, ih]

def admissible (p : Phase) : Message → Prop
  | .removed entries => p = .dropped ∧ entries ≠ []
  | .logs entries => p = .replayed ∧ entries ≠ []
  | .side _ => p = .dropped
  | _ => False

theorem validBatch (p : Phase) (logs : List Nat) (h : logs ≠ []) :
    admissible p (batch p logs) := by
  cases p <;> simp [admissible, batch, h]

theorem validBlock (p : Phase) (block : Nat) (m : Message) (mem : m ∈ notifyBlock p block) :
    admissible p m := by
  cases p <;> simp [notifyBlock] at mem
  subst m
  rfl

theorem noEmptyBatches (limit : Nat) (p : Phase) (pending : List Nat) (blocks : List Segment) :
    ∀ m ∈ notify limit p pending blocks, admissible p m := by
  induction blocks generalizing pending with
  | nil =>
    cases pending with
    | nil => simp [notify]
    | cons x xs =>
      simp only [notify, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
      rintro _ rfl
      exact validBatch p _ (by simp)
  | cons x xs ih =>
    intro m h
    simp only [notify, List.mem_append] at h
    rcases h with h | h
    · exact validBlock p x.block m h
    split at h
    · rename_i long
      rcases List.mem_cons.mp h with rfl | h
      · exact validBatch p _ (by intro nil; simp [nil] at long)
      · exact ih [] _ h
    · exact ih _ _ h

#print axioms batchContents
#print axioms blockContents
#print axioms logsInOrder
#print axioms droppedOrder
#print axioms noReplaySide
#print axioms validBatch
#print axioms validBlock
#print axioms noEmptyBatches

end Ghost.Publication
