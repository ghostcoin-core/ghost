import Batch
import Retention

namespace Ghost.Storage

def lookup (x : Input) := Action.getTD x.block.parent (parentHeight x.block.height)

def attempted (x : Input) (ptd : Nat) : List Action :=
  [lookup x, .write (blockBatch x.block ptd)]

def stateCall (x : Input) (ptd : Nat) : List Action :=
  attempted x ptd ++ [Action.ack .batch, .commit x.block.height x.deleteEmpty]

def committed (x : Input) (ptd : Nat) : List Action :=
  stateCall x ptd ++ [Action.ack .state]

theorem unknownParent (x : Input) (missing : x.parentTD = none) :
    writeBlockWithState x = ⟨.error .ancestor 0, [lookup x]⟩ := by
  simp [writeBlockWithState, missing, lookup]

-- A critical log exits the process. The failed batch's persistence is
-- unspecified and no state commit is attempted via this path.
theorem batchCritical (x : Input) (ptd : Nat) (parent : x.parentTD = some ptd)
    (critical : x.batchFailed = true) :
    writeBlockWithState x = ⟨.critical, attempted x ptd⟩ := by
  simp [writeBlockWithState, parent, critical, attempted, lookup]

theorem stateFailure (x : Input) (ptd e : Nat) (parent : x.parentTD = some ptd)
    (batchOK : x.batchFailed = false) (failed : x.stateError = some e) :
    writeBlockWithState x = ⟨.error .state e, stateCall x ptd⟩ := by
  simp [writeBlockWithState, writeState, parent, batchOK, failed, before, stateCall, attempted, lookup]

theorem afterState (x : Input) (ptd : Nat) (parent : x.parentTD = some ptd)
    (batchOK : x.batchFailed = false) (stateOK : x.stateError = none) :
    writeBlockWithState x = before (committed x ptd) (persistTrie x) := by
  simp [writeBlockWithState, writeState, parent, batchOK, stateOK, before, committed,
    stateCall, attempted, lookup]

theorem pathFirst (disabled : Bool) : mode true disabled = .path := rfl

theorem pathReturn (x : Input) (ptd : Nat) (parent : x.parentTD = some ptd)
    (batchOK : x.batchFailed = false) (stateOK : x.stateError = none) (path : x.mode = .path) :
    writeBlockWithState x = ⟨.success, committed x ptd⟩ := by
  simp [afterState x ptd parent batchOK stateOK, persistTrie, before, path]

theorem archiveFailure (x : Input) (ptd e : Nat) (parent : x.parentTD = some ptd)
    (batchOK : x.batchFailed = false) (stateOK : x.stateError = none)
    (archive : x.mode = .archive) (failed : x.archiveError = some e) :
    writeBlockWithState x =
      ⟨.error .archive e, committed x ptd ++ [Action.archive x.root]⟩ := by
  simp [afterState x ptd parent batchOK stateOK, persistTrie, before, archive, failed]

theorem archiveReturn (x : Input) (ptd : Nat) (parent : x.parentTD = some ptd)
    (batchOK : x.batchFailed = false) (stateOK : x.stateError = none)
    (archive : x.mode = .archive) (flushed : x.archiveError = none) :
    writeBlockWithState x =
      ⟨.success, committed x ptd ++ [Action.archive x.root, .ack .archive]⟩ := by
  simp [afterState x ptd parent batchOK stateOK, persistTrie, before, archive, flushed]

theorem cachedReturn (x : Input) (ptd : Nat) (parent : x.parentTD = some ptd)
    (batchOK : x.batchFailed = false) (stateOK : x.stateError = none) (cached : x.mode = .cached) :
    writeBlockWithState x = ⟨.success, committed x ptd ++ [Action.maintain (maintain x)]⟩ := by
  simp [afterState x ptd parent batchOK stateOK, persistTrie, before, cached]

theorem successIff (x : Input) :
    (writeBlockWithState x).exit = .success ↔
      x.parentTD ≠ none ∧ x.batchFailed = false ∧ x.stateError = none ∧
      (x.mode = .archive → x.archiveError = none) := by
  cases p : x.parentTD with
  | none => simp [unknownParent x p]
  | some d =>
    cases b : x.batchFailed with
    | true => simp [batchCritical x d p b]
    | false =>
      cases s : x.stateError with
      | some e => simp [stateFailure x d e p b s]
      | none =>
        cases m : x.mode <;> cases a : x.archiveError <;>
          simp [afterState x d p b s, before, persistTrie, m, a]

theorem criticalIff (x : Input) :
    (writeBlockWithState x).exit = .critical ↔ x.parentTD ≠ none ∧ x.batchFailed = true := by
  cases p : x.parentTD with
  | none => simp [unknownParent x p]
  | some d =>
    cases b : x.batchFailed with
    | true => simp [batchCritical x d p b]
    | false =>
      cases s : x.stateError with
      | some e => simp [stateFailure x d e p b s]
      | none =>
        cases m : x.mode <;> cases a : x.archiveError <;>
          simp [afterState x d p b s, before, persistTrie, m, a]

-- The batch is submitted exactly once whenever the parent TD exists,
-- irrespective of all later outcomes. Submission alone is not an acknowledgment.
theorem batchAttempts (x : Input) :
    batches (writeBlockWithState x) = x.parentTD.toList.map (blockBatch x.block) := by
  cases p : x.parentTD with
  | none => simp [unknownParent x p, batches, lookup]
  | some d =>
    cases b : x.batchFailed with
    | true => simp [batchCritical x d p b, batches, attempted, lookup]
    | false =>
      cases s : x.stateError with
      | some e => simp [stateFailure x d e p b s, batches, stateCall, attempted, lookup]
      | none =>
        cases m : x.mode <;> cases a : x.archiveError <;>
          simp [afterState x d p b s, before, persistTrie, m, a, batches, committed,
            stateCall, attempted, lookup]

theorem exactAcks (x : Input) :
    acknowledgments (writeBlockWithState x) =
      if x.parentTD = none ∨ x.batchFailed = true then []
      else if x.stateError ≠ none then [.batch]
      else if x.mode = .archive ∧ x.archiveError = none then [.batch, .state, .archive]
      else [.batch, .state] := by
  cases p : x.parentTD with
  | none => simp [unknownParent x p, acknowledgments, lookup]
  | some d =>
    cases b : x.batchFailed with
    | true => simp [batchCritical x d p b, acknowledgments, attempted, lookup]
    | false =>
      cases s : x.stateError with
      | some e => simp [stateFailure x d e p b s, acknowledgments, stateCall, attempted, lookup]
      | none =>
        cases m : x.mode <;> cases a : x.archiveError <;>
          simp [afterState x d p b s, before, persistTrie, m, a, acknowledgments, committed,
            stateCall, attempted, lookup]

theorem retainedPrefix (x : Input) :
    (acknowledgments (writeBlockWithState x)).IsPrefix [.batch, .state, .archive] := by
  rw [exactAcks]
  split
  · exact ⟨[.batch, .state, .archive], rfl⟩
  split
  · exact ⟨[.state, .archive], rfl⟩
  split
  · exact ⟨[], rfl⟩
  · exact ⟨[.archive], rfl⟩

theorem batchAckIff (x : Input) :
    .batch ∈ acknowledgments (writeBlockWithState x) ↔
      x.parentTD ≠ none ∧ x.batchFailed = false := by
  rw [exactAcks]
  grind

theorem stateAckIff (x : Input) :
    .state ∈ acknowledgments (writeBlockWithState x) ↔
      x.parentTD ≠ none ∧ x.batchFailed = false ∧ x.stateError = none := by
  rw [exactAcks]
  grind

theorem archiveAckIff (x : Input) :
    .archive ∈ acknowledgments (writeBlockWithState x) ↔
      x.mode = .archive ∧ (writeBlockWithState x).exit = .success := by
  rw [exactAcks, successIff]
  grind

#print axioms unknownParent
#print axioms batchCritical
#print axioms stateFailure
#print axioms afterState
#print axioms pathFirst
#print axioms pathReturn
#print axioms archiveFailure
#print axioms archiveReturn
#print axioms cachedReturn
#print axioms successIff
#print axioms criticalIff
#print axioms batchAttempts
#print axioms exactAcks
#print axioms retainedPrefix
#print axioms batchAckIff
#print axioms stateAckIff
#print axioms archiveAckIff

end Ghost.Storage
