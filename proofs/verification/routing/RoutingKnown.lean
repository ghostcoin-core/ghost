import RoutingDispatch

namespace Ghost.Routing

theorem enterIff (ctx : Context) (rows : List Row) :
    start ctx rows =
      if (flags (current rows)).known && (!ctx.enter.enabled || ctx.enter.current ||
          parentRoot ctx.enter == .absent) then trimKnown ctx 0 rows
      else dispatch ctx 0 rows := by
  simp [start, skipIff, or_assoc]

theorem reenterIff (b : Row) :
    reenter b = true ↔ b.reorg = true ∧ (b.above = true ∨ b.canonical = false) := by
  simp [reenter]

theorem forkFailure (ctx : Context) (i : Nat) (b : Row) (rows : List Row)
    (known : skip b.err b.scan = true) (failed : b.forkErr.isSome = true) :
    trimKnown ctx i (b :: rows) = ⟨[.fork i], .returned ⟨i, b.forkErr⟩⟩ := by
  rw [trimKnown, if_pos known, if_pos failed]
  rfl

-- ReorgNeeded assigned err before break. On this path the error is nil,
-- so even a changed snapshot observation cannot activate the write loop.
theorem forkBreak (ctx : Context) (i : Nat) (b : Row) (rows : List Row)
    (known : skip b.err b.scan = true) (ok : b.forkErr = none)
    (change : reenter b = true) :
    trimKnown ctx i (b :: rows) = ⟨[.fork i], .normal ⟨i, none⟩⟩ := by
  rw [trimKnown, if_pos known, if_neg (by simp [ok]), if_pos change, rewriteKnown]
  rfl

theorem writeFailure (ctx : Context) (i : Nat) (b : Row) (rows : List Row)
    (known : skip b.err b.rewrite = true) (failed : b.writeErr.isSome = true) :
    rewriteKnown ctx i (b :: rows) = ⟨[.write i], .returned ⟨i, b.writeErr⟩⟩ := by
  rw [rewriteKnown, if_pos known, if_pos failed]
  rfl

def Ignored (b : Row) : Prop :=
  skip b.err b.scan = true ∧ b.forkErr = none ∧ reenter b = false

def Written (b : Row) : Prop := skip b.err b.rewrite = true ∧ b.writeErr = none

def ignores (i n : Nat) : List Event :=
  (List.range' i n).flatMap fun j => [.fork j, .stats 0 1]

def writes (i n : Nat) : List Event :=
  (List.range' i n).flatMap fun j => [.write j, .mark j]

theorem ignoredPrefix (ctx : Context) (i : Nat) (pre rest : List Row)
    (known : ∀ b ∈ pre, Ignored b) :
    trimKnown ctx i (pre ++ rest) =
      emit (ignores i pre.length) (trimKnown ctx (i + pre.length) rest) := by
  induction pre generalizing i with
  | nil => simp [ignores, emit]
  | cons b pre ih =>
    obtain ⟨skipIt, ok, keep⟩ := known b (by simp)
    have next := ih (i + 1) (fun x h => known x (by simp [h]))
    have offset : i + (b :: pre).length = i + 1 + pre.length := by simp; omega
    rw [List.cons_append, trimKnown, if_pos skipIt, if_neg (by simp [ok]),
      if_neg (by simp [keep]), next, offset]
    simp [emit, ignores, List.range'_succ]

theorem writtenPrefix (ctx : Context) (i : Nat) (pre rest : List Row)
    (known : ∀ b ∈ pre, Written b) :
    rewriteKnown ctx i (pre ++ rest) =
      emit (writes i pre.length) (rewriteKnown ctx (i + pre.length) rest) := by
  induction pre generalizing i with
  | nil => simp [writes, emit]
  | cons b pre ih =>
    obtain ⟨skipIt, ok⟩ := known b (by simp)
    have next := ih (i + 1) (fun x h => known x (by simp [h]))
    have offset : i + (b :: pre).length = i + 1 + pre.length := by simp; omega
    rw [List.cons_append, rewriteKnown, if_pos skipIt, if_neg (by simp [ok]), next, offset]
    simp [emit, writes, List.range'_succ]

theorem knownToDispatch (ctx : Context) (pre : List Row) (b : Row) (rest : List Row)
    (entered : skip (current (pre ++ b :: rest)) ctx.enter = true)
    (known : ∀ item ∈ pre, Ignored item)
    (first : skip b.err b.scan = false) (second : skip b.err b.rewrite = false) :
    start ctx (pre ++ b :: rest) =
      emit (ignores 0 pre.length) (dispatch ctx pre.length (b :: rest)) := by
  rw [start, if_pos entered, ignoredPrefix _ _ _ _ known, Nat.zero_add, trimKnown,
    if_neg (by simp [first]), rewriteKnown, if_neg (by simp [second])]

theorem allIgnored (ctx : Context) (rows : List Row)
    (entered : skip (current rows) ctx.enter = true) (known : ∀ b ∈ rows, Ignored b) :
    start ctx rows = ⟨ignores 0 rows.length, .normal ⟨rows.length, none⟩⟩ := by
  have prefixResult := ignoredPrefix ctx 0 rows [] known
  rw [List.append_nil, Nat.zero_add] at prefixResult
  rw [start, if_pos entered, prefixResult, trimKnown, rewriteKnown, cleanHandoff _ _ _ rfl]
  simp [emit]

-- A fresh future result *after* skipped blocks enters the leading queue
-- at a nonzero index. Unless it also matches unknown ancestor, the loop
-- stops before the first attempted addition.
theorem futureAfterIgnored (ctx : Context) (pre : List Row) (b : Row) (rest : List Row)
    (entered : skip (current (pre ++ b :: rest)) ctx.enter = true)
    (known : ∀ item ∈ pre, Ignored item) (nonempty : 0 < pre.length)
    (fresh : (flags b.err).known = false) (pruned : (flags b.err).pruned = false)
    (future : (flags b.err).future = true) (other : (flags b.err).unknown = false) :
    start ctx (pre ++ b :: rest) =
      ⟨ignores 0 pre.length ++ [.stats (pre.length + 1) (rest.length + 1)],
        .returned ⟨pre.length, b.err⟩⟩ := by
  have keep (s : Snapshots) : skip b.err s = false := by simp [skip, fresh]
  rw [knownToDispatch _ _ _ _ entered known (keep _) (keep _),
    futureQueue _ _ (b :: rest) pruned (by simp [deferred, current, future]),
    firstUnrelated .leading pre.length b rest (by rw [leadingAfterTrim _ _ nonempty, other])]
  rfl

def noWrites (events : List Event) : Prop := ∀ i, Event.write i ∉ events

theorem queueNoWrites (m : Mode) (i : Nat) (rows : List Row) : noWrites (queue m i rows).events := by
  induction rows generalizing i with
  | nil => simp [noWrites, queue, queueEnd, emit, finish]
  | cons b rows ih =>
    have next := ih (i + 1)
    unfold noWrites at *
    rw [queue]
    split
    · cases h : admission b.time <;> cases m <;> simp [attempt, h, emit, counted, finish, next]
    · simp [queueEnd, emit, finish]

theorem dispatchNoWrites (ctx : Context) (i : Nat) (rows : List Row) :
    noWrites (dispatch ctx i rows).events := by
  rw [dispatch]
  split
  · split <;> simp [noWrites, emit, finish]
  · split
    · exact queueNoWrites _ _ _
    · split <;> simp [noWrites, emit, finish]

-- Stable decisions are a hypothesis. Snapshot availability may change
-- between calls, in which case writtenPrefix and writeFailure apply.
theorem stableNoWrites (ctx : Context) (i : Nat) (rows : List Row)
    (stable : ∀ b ∈ rows, skip b.err b.scan = skip b.err b.rewrite) :
    noWrites (trimKnown ctx i rows).events := by
  induction rows generalizing i with
  | nil => rw [trimKnown, rewriteKnown]; exact dispatchNoWrites _ _ _
  | cons b rows ih =>
    by_cases known : skip b.err b.scan = true
    · by_cases failed : b.forkErr.isSome = true
      · rw [forkFailure _ _ _ _ known failed]
        simp [noWrites]
      have ok : b.forkErr = none := by simpa using failed
      by_cases change : reenter b = true
      · rw [forkBreak _ _ _ _ known ok change]
        simp [noWrites]
      have next := ih (i + 1) (fun x h => stable x (by simp [h]))
      rw [trimKnown, if_pos known, if_neg failed, if_neg change]
      simpa [noWrites, emit] using next
    · rw [trimKnown, if_neg known, rewriteKnown, ← stable b (by simp), if_neg known]
      exact dispatchNoWrites _ _ _

end Ghost.Routing

#print axioms Ghost.Routing.enterIff
#print axioms Ghost.Routing.reenterIff
#print axioms Ghost.Routing.forkFailure
#print axioms Ghost.Routing.forkBreak
#print axioms Ghost.Routing.writeFailure
#print axioms Ghost.Routing.ignoredPrefix
#print axioms Ghost.Routing.writtenPrefix
#print axioms Ghost.Routing.knownToDispatch
#print axioms Ghost.Routing.allIgnored
#print axioms Ghost.Routing.futureAfterIgnored
#print axioms Ghost.Routing.queueNoWrites
#print axioms Ghost.Routing.dispatchNoWrites
#print axioms Ghost.Routing.stableNoWrites
