import RoutingGates

namespace Ghost.Routing

-- The head of a batch is the only position at which the leading queue
-- can accept a block without an unknown-ancestor result. The post-loop
-- queue is entered after an unconditional attempt on a future block.
theorem eligibleIff (mode : Mode) (i : Nat) (err : Err) :
    eligible mode i err = true ↔
      (mode = .leading ∧ i = 0) ∨ (flags err).unknown = true := by
  cases mode <;> simp [eligible]

theorem leadingAfterTrim (i : Nat) (err : Err) (later : 0 < i) :
    eligible .leading i err = (flags err).unknown := by
  simp [eligible, Nat.ne_of_gt later]

theorem firstLate (mode : Mode) (i : Nat) (b : Row) (rows : List Row)
    (accept : eligible mode i b.err = true) (late : deadline b.time < b.time.stamp) :
    queue mode i (b :: rows) =
      ⟨[.attempt i], .returned ⟨i, some (.late b.time.stamp (deadline b.time))⟩⟩ := by
  rw [queue, if_pos accept, attempt, rejectedFirst b.time late]
  rfl

theorem firstUnrelated (mode : Mode) (i : Nat) (b : Row) (rows : List Row)
    (unrelated : eligible mode i b.err = false) :
    queue mode i (b :: rows) =
      ⟨[.stats (if mode = .leading then i + 1 else 0) (rows.length + 1)],
        .returned ⟨i, b.err⟩⟩ := by
  rw [queue, if_neg (by simp [unrelated])]
  rfl

def Ready (mode : Mode) : Nat → List Row → Prop
  | _, [] => True
  | i, b :: rest =>
    eligible mode i b.err = true ∧ b.time.stamp ≤ deadline b.time ∧ Ready mode (i + 1) rest

def scheduled (mode : Mode) : Nat → List Row → List Event
  | _, [] => []
  | i, b :: rest =>
    [.attempt i] ++ (if b.time.zeroDifficulty then [] else [.add i]) ++
    (if mode = .following then [.stats 1 0] else []) ++ scheduled mode (i + 1) rest

theorem queuePrefix (mode : Mode) (i : Nat) (pre rest : List Row) (ready : Ready mode i pre) :
    queue mode i (pre ++ rest) =
      emit (scheduled mode i pre) (queue mode (i + pre.length) rest) := by
  induction pre generalizing i with
  | nil => simp [scheduled, emit]
  | cons b pre ih =>
    obtain ⟨go, timely, more⟩ := ready
    have next := ih _ more
    have offset : i + (b :: pre).length = i + 1 + pre.length := by simp; omega
    rw [List.cons_append, queue, if_pos go, next, offset]
    cases mode <;> cases hz : b.time.zeroDifficulty <;>
      simp [attempt, counted, scheduled, admission, UInt64.not_lt.mpr timely, hz, emit]

def attempts (events : List Event) : List Nat :=
  events.filterMap fun | .attempt i => some i | _ => none

def additions (events : List Event) : List Nat :=
  events.filterMap fun | .add i => some i | _ => none

theorem attemptsOrdered (mode : Mode) (i : Nat) (rows : List Row) :
    attempts (scheduled mode i rows) = List.range' i rows.length := by
  induction rows generalizing i with
  | nil => simp [attempts, scheduled]
  | cons b rows ih =>
    unfold attempts at *
    cases mode <;> cases hz : b.time.zeroDifficulty <;>
      simp [scheduled, List.range'_succ, hz, ih]

theorem additionsOrdered (mode : Mode) (i : Nat) (rows : List Row) :
    additions (scheduled mode i rows) =
      ((rows.zipIdx i).filter fun x => !x.1.time.zeroDifficulty).map Prod.snd := by
  induction rows generalizing i with
  | nil => simp [additions, scheduled]
  | cons b rows ih =>
    unfold additions at *
    cases mode <;> cases hz : b.time.zeroDifficulty <;>
      simp [scheduled, List.zipIdx_cons, hz, ih]

-- The queued statistic at successful leading termination is it.index+1,
-- even for the past-end sentinel. It does not count add events.
theorem queuedThroughEnd (mode : Mode) (i : Nat) (rows : List Row) (ready : Ready mode i rows) :
    queue mode i rows =
      ⟨scheduled mode i rows ++ [.stats (if mode = .leading then i + rows.length + 1 else 0) 0],
        .returned ⟨i + rows.length, none⟩⟩ := by
  have full := queuePrefix mode i rows [] ready
  rw [List.append_nil] at full
  rw [full, queue]
  rfl

theorem lateAfterPrefix (mode : Mode) (i : Nat) (pre : List Row) (b : Row) (rest : List Row)
    (ready : Ready mode i pre) (go : eligible mode (i + pre.length) b.err = true)
    (late : deadline b.time < b.time.stamp) :
    queue mode i (pre ++ b :: rest) =
      ⟨scheduled mode i pre ++ [.attempt (i + pre.length)],
        .returned ⟨i + pre.length, some (.late b.time.stamp (deadline b.time))⟩⟩ := by
  rw [queuePrefix _ _ _ _ ready, firstLate _ _ _ _ go late]
  rfl

theorem stopAfterPrefix (mode : Mode) (i : Nat) (pre : List Row) (b : Row) (rest : List Row)
    (ready : Ready mode i pre) (stop : eligible mode (i + pre.length) b.err = false) :
    queue mode i (pre ++ b :: rest) =
      ⟨scheduled mode i pre ++
        [.stats (if mode = .leading then i + pre.length + 1 else 0) (rest.length + 1)],
       .returned ⟨i + pre.length, b.err⟩⟩ := by
  rw [queuePrefix _ _ _ _ ready, firstUnrelated _ _ _ _ stop]
  rfl

theorem postFuture (i : Nat) (b : Row) (rest : List Row)
    (future : (flags b.err).future = true) :
    postLoop i (b :: rest) = attempt i b.time (queue .following (i + 1) rest) := by
  simp [postLoop, future]

theorem postOther (i : Nat) (rows : List Row) (other : (flags (current rows)).future = false) :
    postLoop i rows = ⟨[.stats 0 rows.length], .returned ⟨i, current rows⟩⟩ := by
  cases rows with
  | nil => rfl
  | cons b rows =>
    rw [postLoop, if_neg (by simpa [current] using other)]
    rfl

end Ghost.Routing

#print axioms Ghost.Routing.eligibleIff
#print axioms Ghost.Routing.leadingAfterTrim
#print axioms Ghost.Routing.firstLate
#print axioms Ghost.Routing.firstUnrelated
#print axioms Ghost.Routing.queuePrefix
#print axioms Ghost.Routing.attemptsOrdered
#print axioms Ghost.Routing.additionsOrdered
#print axioms Ghost.Routing.queuedThroughEnd
#print axioms Ghost.Routing.lateAfterPrefix
#print axioms Ghost.Routing.stopAfterPrefix
#print axioms Ghost.Routing.postFuture
#print axioms Ghost.Routing.postOther
