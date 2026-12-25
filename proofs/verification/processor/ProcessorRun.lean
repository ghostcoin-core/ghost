import ProcessorStep

namespace Ghost.Processor
open Ghost.TxGate

def visit (i : Nat) (setContext : Bool) (handler : Option ProcessorHandler) (r : Report) : Report :=
  { r with checks := i :: r.checks
           contexts := if setContext then i :: r.contexts else r.contexts
           handlers := handler.toList ++ r.handlers }

-- The loop visits each index before inspecting the result. Only a successful
-- handler appends a receipt, and only that case reaches the next iteration.
def loop (b : Block) (c : Cursor) (i : Nat) (a : Output) : List Tx → Report
  | [] => nodeComplete (nodeReady c) b a
  | t :: xs =>
    visit i (prepared b t).isSome ((invoked b t xs).map Plan.handler)
      (match step b c t xs with
       | none => { failure := some (.transaction i) }
       | some next => loop b next (i + 1) (nodeAppend a t) xs)

def process (b : Block) (xs : List Tx) : Report := loop b .empty 0 {} xs

def withdrawalsAllowed (b : Block) : Prop :=
  b.withdrawals = 0 ∨ b.byTime = true ∨ b.byHeight = true

def passes (b : Block) (c : Cursor) : List Tx → Prop
  | [] => nodeReady c = true ∧ withdrawalsAllowed b
  | t :: xs => ∃ d, eligible b t = true ∧ t.handlerOK = true ∧
                         transition c t xs = some d ∧ passes b d xs

def collect (a : Output) (xs : List Tx) : Output :=
  { receipts := a.receipts ++ xs.map Tx.receipt
    logs := a.logs ++ xs.flatMap visibleLogs
    gas := (xs.getLast?.map Tx.gasAfter).getD a.gas }

theorem completeIff (ready : Bool) (b : Block) (a : Output) :
    (nodeComplete ready b a).failure = none ↔ ready = true ∧ withdrawalsAllowed b := by
  cases ready <;> cases ht : b.byTime <;> cases hn : b.byHeight <;>
    simp [nodeComplete, withdrawalsAllowed, ht, hn]
  split <;> simp <;> omega

theorem finalizedOnce (a : Output) (b : Block) (ok : withdrawalsAllowed b) :
    nodeComplete true b a = { out := a, finalized := 1 } := by
  rcases ok with empty | time | height <;> simp [nodeComplete, *]

theorem passesCons (b : Block) (c : Cursor) (t : Tx) (xs : List Tx) :
    passes b c (t :: xs) ↔ ∃ d, step b c t xs = some d ∧ passes b d xs := by
  simp only [passes, stepPasses, and_assoc]

theorem successIff (b : Block) (c : Cursor) (i : Nat) (a : Output) (xs : List Tx) :
    (loop b c i a xs).failure = none ↔ passes b c xs := by
  induction xs generalizing c i a with
  | nil => exact completeIff (nodeReady c) b a
  | cons t xs ih =>
    rw [passesCons, loop]
    cases h : step b c t xs <;> simp [visit, ih]

theorem successGuards (b : Block) (c : Cursor) (xs : List Tx)
    (h : passes b c xs) :
    withdrawalsAllowed b ∧
    ∀ t ∈ xs, admittedTxType t.kind = true ∧ t.handlerOK = true ∧
      (if t.kind = nodeGhostAccountTxType then t.messageOK else b.chain) = true := by
  induction xs generalizing c with
  | nil => exact ⟨h.2, by simp⟩
  | cons t xs ih =>
    obtain ⟨d, ok, tx, _, rest⟩ := h
    have tail := ih d rest
    refine ⟨tail.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · obtain ⟨ha, hp⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨ha, tx, hp⟩
    · exact tail.2 x mem

theorem collectCons (a : Output) (t : Tx) (xs : List Tx)
    (ha : admittedTxType t.kind = true) :
    collect (nodeAppend a t) xs = collect a (t :: xs) := by
  rw [appendExact a t ha]
  cases xs <;> simp [collect, List.getLast?_cons]

theorem loopSuccess (b : Block) (c : Cursor) (i : Nat) (a : Output) (xs : List Tx)
    (h : passes b c xs) :
    loop b c i a xs =
      { out := collect a xs, checks := List.range' i xs.length,
        contexts := List.range' i xs.length,
        handlers := xs.flatMap (fun t => (processorRoute t.kind).toList), finalized := 1 } := by
  induction xs generalizing c i a with
  | nil =>
    obtain ⟨ready, ok⟩ := h
    simp [loop, ready, finalizedOnce a b ok, collect]
  | cons t xs ih =>
    obtain ⟨d, stepped, rest⟩ := (passesCons b c t xs).mp h
    have ok := ((stepPasses b c d t xs).mp stepped).1
    have ha := (Bool.and_eq_true_iff.mp ok).1
    rw [loop, stepped, contextGuard, ok, invokedRoute b c d t xs stepped]
    simp only [ih d (i + 1) (nodeAppend a t) rest, collectCons a t xs ha,
      List.length_cons, List.range'_succ, visit, ↓reduceIte, List.flatMap_cons]

theorem successOutput (b : Block) (xs : List Tx) (h : (process b xs).failure = none) :
    process b xs = {
      out := ⟨xs.map Tx.receipt, xs.flatMap visibleLogs,
        (xs.getLast?.map Tx.gasAfter).getD 0⟩
      checks := List.range xs.length
      contexts := List.range xs.length
      handlers := xs.flatMap (fun t => (processorRoute t.kind).toList)
      finalized := 1 } := by
  have hp := (successIff b .empty 0 {} xs).mp h
  simp [process, loopSuccess _ _ _ _ _ hp, collect, List.range_eq_range']

theorem receiptCount (b : Block) (xs : List Tx) (h : (process b xs).failure = none) :
    (process b xs).out.receipts.length = xs.length := by
  simp [successOutput _ _ h]

-- The observable output is empty on every error. This is a statement
-- about the API, with no inference about rollback of the supplied StateDB.
theorem failureOutput (b : Block) (c : Cursor) (i : Nat) (a : Output) (xs : List Tx)
    (h : (loop b c i a xs).failure ≠ none) :
    (loop b c i a xs).out = {} ∧ (loop b c i a xs).finalized = 0 := by
  induction xs generalizing c i a with
  | nil =>
    unfold loop nodeComplete at *
    split <;> simp_all
    split <;> simp_all
  | cons t xs ih =>
    rw [loop] at *
    cases hs : step b c t xs with
    | none => simp [visit]
    | some d =>
      rw [hs] at h
      exact ih d (i + 1) (nodeAppend a t) h

theorem firstError (b : Block) (c : Cursor) (i : Nat) (a : Output) (t : Tx) (xs : List Tx)
    (h : step b c t xs = none) :
    loop b c i a (t :: xs) = {
      failure := some (.transaction i), checks := [i],
      contexts := if eligible b t then [i] else []
      handlers := ((invoked b t xs).map Plan.handler).toList } := by
  simp [loop, h, contextGuard, visit]

-- At an error the loop checked exactly the prefix through that index.
-- Its context was set only if preparation succeeded. A root can read a
-- later transaction to build its list, without executing that transaction.
theorem failurePrefix (b : Block) (c : Cursor) (i : Nat) (a : Output) (xs : List Tx)
    (j : Nat) (h : (loop b c i a xs).failure = some (.transaction j)) :
    ∃ k, j = i + k ∧ k < xs.length ∧
      (loop b c i a xs).checks = List.range' i (k + 1) ∧
      ((loop b c i a xs).contexts = List.range' i k ∨
       (loop b c i a xs).contexts = List.range' i (k + 1)) := by
  induction xs generalizing c i a with
  | nil =>
    simp only [loop, nodeComplete] at h
    split at h
    · cases h
    · split at h <;> cases h
  | cons t xs ih =>
    cases hs : step b c t xs with
    | none =>
      rw [firstError b c i a t xs hs] at *
      have eq : i = j := by simpa using h
      refine ⟨0, ?_⟩
      cases eligible b t <;> simp [eq, List.range'_succ]
    | some d =>
      have ok := ((stepPasses _ _ _ _ _).mp hs).1
      simp only [loop, hs, contextGuard, ok, visit, ↓reduceIte] at h ⊢
      obtain ⟨k, jk, lt, checks, contexts⟩ := ih d (i + 1) (nodeAppend a t) h
      refine ⟨k + 1, by omega, by simpa using lt, ?_, ?_⟩
      · rw [List.range'_succ]
        exact congrArg (i :: ·) checks
      · rcases contexts with a1 | a2
        · left
          rw [List.range'_succ]
          exact congrArg (i :: ·) a1
        · right
          rw [List.range'_succ]
          exact congrArg (i :: ·) a2

end Ghost.Processor

#print axioms Ghost.Processor.completeIff
#print axioms Ghost.Processor.finalizedOnce
#print axioms Ghost.Processor.passesCons
#print axioms Ghost.Processor.successIff
#print axioms Ghost.Processor.successGuards
#print axioms Ghost.Processor.collectCons
#print axioms Ghost.Processor.loopSuccess
#print axioms Ghost.Processor.successOutput
#print axioms Ghost.Processor.receiptCount
#print axioms Ghost.Processor.failureOutput
#print axioms Ghost.Processor.firstError
#print axioms Ghost.Processor.failurePrefix
