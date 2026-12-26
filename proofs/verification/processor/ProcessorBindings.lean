import ProcessorPairing

namespace Ghost.Processor
open Ghost.TxGate

/-!
A Go nil slice is none. A non-nil slice is some xs even when xs is empty.
The processor starts empty, installs only a nonempty checked list and never
rewrites its entries. Counts are modeled as naturals. The read bound before
increment keeps the next index within the length of the Go slice.
-/
def storeCursor : Cursor → BindingStore
  | .empty => ⟨none, 0⟩
  | .loaded bs n => ⟨some bs, n⟩

def cursorValid : Cursor → Prop
  | .empty => True
  | .loaded bs n => bs ≠ [] ∧ n ≤ bs.length

def represents (s : BindingStore) (c : Cursor) : Prop :=
  s = storeCursor c ∧ cursorValid c

theorem storeInitial : represents ⟨none, 0⟩ .empty :=
  ⟨rfl, trivial⟩

theorem storeShape (s : BindingStore) (c : Cursor) (rep : represents s c) :
    (s.bindings = none ↔ c = .empty) ∧ s.bindings ≠ some [] ∧
    s.next ≤ (s.bindings.getD []).length := by
  obtain ⟨rfl, h⟩ := rep
  cases c <;> simp_all [storeCursor, cursorValid]

theorem storeInstallExact (c : Cursor) (xs : List Tx) (bs : List Nat) :
    nodeStoreInstall (storeCursor c) xs bs = (nodeInstall c xs bs).map storeCursor := by
  cases c with
  | empty =>
    cases bs with
    | nil => rfl
    | cons x ys =>
      by_cases hs : nodeScan xs = some (x :: ys) <;>
        simp [nodeStoreInstall, storeCursor, nodeInstall, hs]
  | loaded => rfl

theorem storeConsumeExact (c : Cursor) (current : Nat) :
    nodeStoreConsume (storeCursor c) current = (nodeConsume c current).map storeCursor := by
  cases c with
  | empty => rfl
  | loaded bs i =>
    simp only [nodeStoreConsume, storeCursor, nodeConsume]
    split
    · rfl
    · split <;> rfl

theorem storeReadyExact (c : Cursor) :
    nodeStoreReady (storeCursor c) = nodeReady c := by
  cases c <;> rfl

-- Capture the private fields only on the continuing path. A binding
-- handler can fail after its increment. Such a path has no next iteration.
def storeStep (b : Block) (s : BindingStore) (t : Tx) (xs : List Tx) :
    Option BindingStore :=
  if eligible b t && t.handlerOK then
    if t.kind = nodeGhostPublicRootTxType then nodeStoreInstall s xs t.claimed
    else if t.kind = nodeGhostBindingTxType then nodeStoreConsume s t.current
    else some s
  else none

theorem storeStepExact (b : Block) (c : Cursor) (t : Tx) (xs : List Tx) :
    storeStep b (storeCursor c) t xs = (step b c t xs).map storeCursor := by
  rw [stepExact]
  simp only [storeStep, transition, storeInstallExact, storeConsumeExact]
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

theorem storeStepValid (b : Block) (t : Tx) (xs : List Tx) (c d : Cursor)
    (valid : cursorValid c) (hs : step b c t xs = some d) : cursorValid d := by
  rw [stepExact] at hs
  split at hs
  · unfold transition at hs
    split at hs
    · cases c with
      | empty =>
        obtain ⟨ne, _, rfl⟩ := (installExact _ _ _).mp hs
        exact ⟨ne, Nat.zero_le _⟩
      | loaded => simp [nodeInstall] at hs
    · split at hs
      · cases c with
        | empty => contradiction
        | loaded bs n =>
          obtain ⟨here, rfl⟩ := (consumeExact _ _ _ _).mp hs
          have bound : n < bs.length := by
            apply Nat.lt_of_not_ge
            intro h
            rw [List.getElem?_eq_none h] at here
            contradiction
          exact ⟨valid.1, bound⟩
      · cases hs
        exact valid
  · contradiction

theorem storeStepRefines (b : Block) (s : BindingStore) (c : Cursor)
    (t : Tx) (xs : List Tx) (rep : represents s c) :
    (storeStep b s t xs = none ↔ step b c t xs = none) ∧
      ∀ result, storeStep b s t xs = some result →
        ∃ d, step b c t xs = some d ∧ represents result d := by
  obtain ⟨rfl, valid⟩ := rep
  rw [storeStepExact]
  cases hs : step b c t xs with
  | none => simp
  | some d =>
    refine ⟨by simp, ?_⟩
    intro result got
    cases got
    exact ⟨d, rfl, rfl, storeStepValid b t xs c d valid hs⟩

def storeLoop (b : Block) (s : BindingStore) (i : Nat) (a : Output) : List Tx → Report
  | [] => nodeComplete (nodeStoreReady s) b a
  | t :: xs =>
    visit i (prepared b t).isSome ((invoked b t xs).map Plan.handler)
      (match storeStep b s t xs with
       | none => { failure := some (.transaction i) }
       | some next => storeLoop b next (i + 1) (nodeAppend a t) xs)

theorem storeLoopExact (b : Block) (c : Cursor) (i : Nat) (a : Output) (xs : List Tx) :
    storeLoop b (storeCursor c) i a xs = loop b c i a xs := by
  induction xs generalizing c i a with
  | nil => simp only [storeLoop, loop, storeReadyExact]
  | cons t xs ih =>
    simp only [storeLoop, loop, storeStepExact]
    cases step b c t xs with
    | none => rfl
    | some d => simp only [Option.map_some, ih]

theorem storeProcessExact (b : Block) (xs : List Tx) :
    storeLoop b ⟨none, 0⟩ 0 {} xs = process b xs :=
  storeLoopExact b .empty 0 {} xs

theorem storeProcessIff (b : Block) (xs : List Tx) :
    (storeLoop b ⟨none, 0⟩ 0 {} xs).failure = none ↔
      withdrawalsAllowed b ∧ guards b xs ∧ paired xs := by
  rw [storeProcessExact, processIff]

end Ghost.Processor

#print axioms Ghost.Processor.storeInitial
#print axioms Ghost.Processor.storeShape
#print axioms Ghost.Processor.storeInstallExact
#print axioms Ghost.Processor.storeConsumeExact
#print axioms Ghost.Processor.storeReadyExact
#print axioms Ghost.Processor.storeStepExact
#print axioms Ghost.Processor.storeStepValid
#print axioms Ghost.Processor.storeStepRefines
#print axioms Ghost.Processor.storeLoopExact
#print axioms Ghost.Processor.storeProcessExact
#print axioms Ghost.Processor.storeProcessIff
