import AncestorBatch

namespace Ghost.Ancestors
open Ghost.Routing

def More (call : RunBatch) (n : Nat) (p : Batch) : Prop :=
  p.heavy = true ∧ (call n p.blocks).result.err = none ∧ (call n p.blocks).stopped = false

def Continuing (call : RunBatch) : Nat → List Batch → Prop
  | _, [] => True
  | n, p :: ps => More call n p ∧ Continuing call (n + 1) ps

theorem sendNext (call : RunBatch) (n : Nat) (p : Batch) (ps : List Batch)
    (ok : More call n p) :
    send call n (p :: ps) = log (requests p) (send call (n + 1) ps) := by
  obtain ⟨full, passed, running⟩ := ok
  simp [send, full, passed, running]

theorem sendPrefix (call : RunBatch) (n : Nat) (pre rest : List Batch)
    (ok : Continuing call n pre) :
    send call n (pre ++ rest) =
      log (pre.flatMap requests) (send call (n + pre.length) rest) := by
  induction pre generalizing n with
  | nil => simp [log]
  | cons p pre ih =>
    obtain ⟨go, more⟩ := ok
    have index : n + (p :: pre).length = n + 1 + pre.length := by simp; omega
    rw [List.cons_append, sendNext _ _ _ _ go, ih _ more, index]
    simp [log]

theorem heavyFailure (call : RunBatch) (n : Nat) (pre : List Batch) (p : Batch) (rest : List Batch)
    (prior : Continuing call n pre) (full : p.heavy = true)
    (failed : (call (n + pre.length) p.blocks).result.err.isSome = true) :
    send call n (pre ++ p :: rest) =
      ⟨pre.flatMap requests ++ requests p, ⟨0, (call (n + pre.length) p.blocks).result.err⟩⟩ := by
  rw [sendPrefix _ _ _ _ prior, send]
  simp [full, failed, log]

theorem stopAfterHeavy (call : RunBatch) (n : Nat) (pre : List Batch) (p : Batch) (rest : List Batch)
    (prior : Continuing call n pre) (full : p.heavy = true)
    (ok : (call (n + pre.length) p.blocks).result.err = none)
    (stop : (call (n + pre.length) p.blocks).stopped = true) :
    send call n (pre ++ p :: rest) =
      ⟨pre.flatMap requests ++ requests p, ⟨0, none⟩⟩ := by
  rw [sendPrefix _ _ _ _ prior, send]
  simp [full, ok, stop, log]

theorem fullEnd (call : RunBatch) (n : Nat) (ps : List Batch) (ok : Continuing call n ps) :
    send call n ps = ⟨ps.flatMap requests, ⟨0, none⟩⟩ := by
  simpa [send, log] using sendPrefix call n ps [] ok

theorem partialEnd (call : RunBatch) (n : Nat) (pre : List Batch) (tail : Batch)
    (prior : Continuing call n pre) (partialBatch : tail.heavy = false) :
    send call n (pre ++ [tail]) =
      ⟨pre.flatMap requests ++ requests tail, (call (n + pre.length) tail.blocks).result⟩ := by
  rw [sendPrefix _ _ _ _ prior, send]
  simp [partialBatch, log]

-- Even a failed or cancelled run performs one exact prefix of the work.
theorem sendTrace (call : RunBatch) (n : Nat) (ps : List Batch) :
    ∃ pre rest, ps = pre ++ rest ∧ (send call n ps).actions = pre.flatMap requests := by
  induction ps generalizing n with
  | nil => exact ⟨[], [], rfl, rfl⟩
  | cons p ps ih =>
    by_cases pass : More call n p
    · obtain ⟨pre, rest, eq, done⟩ := ih (n + 1)
      exact ⟨p :: pre, rest, by rw [eq, List.cons_append],
        by rw [sendNext _ _ _ _ pass]; simp [log, done]⟩
    · refine ⟨[p], ps, rfl, ?_⟩
      cases full : p.heavy <;> cases err : (call n p.blocks).result.err <;>
        cases stop : (call n p.blocks).stopped <;>
        simp_all [More, send, log]

theorem submittedKeys (ps : List Batch) :
    submitted (ps.flatMap requests) = (ps.flatMap Batch.blocks).map Block.key := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold submitted at *
    have loads (blocks : List Block) :
        submitted (blocks.map fun b => .load b.key) = [] := by
      induction blocks <;> simp_all [submitted]
    unfold submitted at loads
    simp [requests, loads, ih]

theorem onlyPrefix (call : RunBatch) (xs : List Block) :
    ∃ remaining, submitted (send call 0 (splitBatches [] 0 xs)).actions ++ remaining =
      xs.map Block.key := by
  obtain ⟨pre, rest, parts, sent⟩ := sendTrace call 0 (splitBatches [] 0 xs)
  have order := splitPreservesOrder [] 0 xs
  rw [parts, List.nil_append] at order
  refine ⟨(rest.flatMap Batch.blocks).map Block.key, ?_⟩
  rw [sent, submittedKeys]
  simpa using congrArg (List.map Block.key) order

theorem completeOrder (call : RunBatch) (xs : List Block)
    (reached : ∀ pre p rest, splitBatches [] 0 xs = pre ++ p :: rest → rest ≠ [] →
      More call pre.length p) :
    submitted (send call 0 (splitBatches [] 0 xs)).actions = xs.map Block.key := by
  have aux (ps : List Batch) (n : Nat)
      (ok : ∀ pre p rest, ps = pre ++ p :: rest → rest ≠ [] → More call (n + pre.length) p) :
      (send call n ps).actions = ps.flatMap requests := by
    induction ps generalizing n with
    | nil => rfl
    | cons p ps ih =>
      by_cases last : ps = []
      · subst ps
        rw [send]
        split <;> try simp [log]
        split <;> try simp
        split <;> simp [send]
      · have go : More call n p := by simpa using ok [] p ps rfl last
        have next := ih (n + 1) (by
          intro pre q rest eq nonempty
          have h := ok (p :: pre) q rest (by simp [eq]) nonempty
          have index : n + (p :: pre).length = n + 1 + pre.length := by simp; omega
          rw [index] at h
          exact h)
        rw [sendNext _ _ _ _ go]
        simp [log, next]
  rw [aux _ 0 (by simpa using reached), submittedKeys, splitPreservesOrder, List.nil_append]

theorem noHeaderAnchor (call : RunBatch) (i : Nat) (path : List Link)
    (cold : ∀ b ∈ path, Through .headers b) :
    rebuild call i path = ⟨checks .headers path, ⟨i, some missing⟩⟩ := by
  simp [rebuild, ranOut _ _ cold, log]

theorem failedHeaderRestore (call : RunBatch) (i : Nat) (path : List Link) (err : Fault)
    (failed : (locate .headers path).out = .failed err) :
    (rebuild call i path).out = ⟨0, some err⟩ := by
  simp [rebuild, failed, log]

theorem anchoredBatches (call : RunBatch) (i : Nat) (pre : List Link) (anchor : Link)
    (older : List Link) (traverse : ∀ b ∈ pre, Through .headers b) (ready : Anchor anchor) :
    rebuild call i (pre ++ anchor :: older) =
      log (checks .headers pre ++ access anchor)
        (send call 0 (splitBatches [] 0 (pre.reverse.map Link.block))) := by
  simp [rebuild, nearest _ _ _ _ traverse ready]

end Ghost.Ancestors

#print axioms Ghost.Ancestors.sendNext
#print axioms Ghost.Ancestors.sendPrefix
#print axioms Ghost.Ancestors.heavyFailure
#print axioms Ghost.Ancestors.stopAfterHeavy
#print axioms Ghost.Ancestors.fullEnd
#print axioms Ghost.Ancestors.partialEnd
#print axioms Ghost.Ancestors.sendTrace
#print axioms Ghost.Ancestors.submittedKeys
#print axioms Ghost.Ancestors.onlyPrefix
#print axioms Ghost.Ancestors.completeOrder
#print axioms Ghost.Ancestors.noHeaderAnchor
#print axioms Ghost.Ancestors.failedHeaderRestore
#print axioms Ghost.Ancestors.anchoredBatches
