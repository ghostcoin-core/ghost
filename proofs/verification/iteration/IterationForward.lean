import IterationTrace

namespace Ghost.Iteration
variable {α ε : Type}

-- A nil result is still a publication and occupies one channel slot.
def published (events : List (Event α ε)) : List (Option ε) :=
  events.filterMap fun
    | .publish err => some err
    | _ => none

def requests (events : List (Event α ε)) : List (Nat × α) :=
  events.filterMap fun
    | .recover genesis block => some (genesis, block)
    | _ => none

theorem scheduleIff (txs : Nat) (err : Option ε) :
    schedules txs err = true ↔ err = none ∧ 0 < txs := by
  cases err <;> simp [schedules]

theorem errorBypassesRecovery (genesis : Nat) (count : α → Nat) (block : α) (err : ε) :
    frame genesis count (block, some err) =
      [.received block (some err), .publish (some err)] := rfl

theorem emptyBypassesRecovery (genesis : Nat) (count : α → Nat) (block : α)
    (err : Option ε) (empty : count block = 0) :
    frame genesis count (block, err) = [.received block err, .publish err] := by
  simp [frame, schedules, empty]

theorem recoverBeforePublish (genesis : Nat) (count : α → Nat) (block : α)
    (txs : 0 < count block) :
    frame genesis count (block, (none : Option ε)) =
      [.received block none, .recover genesis block, .publish none] := by
  simp [frame, schedules, txs]

-- The selected receives form a prefix. There can be additional receives
-- after stop becomes ready if both select arms are ready simultaneously.
theorem forwardPrefix (genesis : Nat) (count : α → Nat) (wins : Nat)
    (rows : List (α × Option ε)) :
    forward genesis count wins rows =
      (rows.take wins).flatMap (frame genesis count) ++ [.done] := by
  induction wins generalizing rows with
  | zero => simp [forward]
  | succ k ih => cases rows <;> simp [forward, ih]

theorem orderedHandoff (genesis : Nat) (count : α → Nat)
    (pre post : List (α × Option ε)) (block : α) (header : Option ε) (wins : Nat) :
    forward genesis count (pre.length + 1 + wins) (pre ++ (block, header) :: post) =
      pre.flatMap (frame genesis count) ++
      frame genesis count (block, header) ++ forward genesis count wins post := by
  induction pre with
  | nil => simp [Nat.add_comm 1 wins, forward]
  | cons row pre ih =>
    have plus : (row :: pre).length + 1 + wins = pre.length + 1 + wins + 1 := by
      simp; omega
    rw [plus, List.cons_append, forward, ih]
    simp

theorem publishedExact (genesis : Nat) (count : α → Nat) (wins : Nat)
    (rows : List (α × Option ε)) :
    published (forward genesis count wins rows) = (rows.take wins).map Prod.snd := by
  induction wins generalizing rows with
  | zero => simp [published, forward]
  | succ k ih =>
    cases rows with
    | nil => simp [published, forward]
    | cons row rows =>
      rw [forward]
      unfold published at *
      unfold frame
      split <;> simp [ih]

theorem requestsExact (genesis : Nat) (count : α → Nat) (wins : Nat)
    (rows : List (α × Option ε)) :
    requests (forward genesis count wins rows) =
      ((rows.take wins).filter (fun r => r.2.isNone && decide (count r.1 > 0))).map
        (fun r => (genesis, r.1)) := by
  induction wins generalizing rows with
  | zero => simp [requests, forward]
  | succ k ih =>
    cases rows with
    | nil => simp [requests, forward]
    | cons row rows =>
      rw [forward]
      unfold requests at *
      by_cases ok : schedules (count row.1) row.2 = true
      · simp only [frame, if_pos ok]
        unfold schedules at ok
        simp [ih, ok]
      · simp only [frame, if_neg ok]
        unfold schedules at ok
        simp [ih, ok]

theorem fitsOutputBuffer (genesis : Nat) (count : α → Nat) (wins : Nat)
    (rows : List (α × Option ε)) :
    (published (forward genesis count wins rows)).length = min wins rows.length ∧
    (published (forward genesis count wins rows)).length ≤ rows.length := by
  rw [publishedExact, List.length_map, List.length_take]
  omega

-- Even if forwarding stopped partway through the batch, every completed
-- handoff supplies exactly that block's header to the body gate.
theorem deliveredStep (genesis : Nat) (count : α → Nat) (wins : Nat)
    (rows : List (α × Option ε)) (i : Nat) (warm : Bool)
    (validate : α → Option ε) (block : α) (header : Option ε)
    (source : rows[i]? = some (block, header)) (delivered : i < wins) :
    let headers := published (forward genesis count wins rows)
    run validate (rows.map Prod.fst) (stateAt headers i warm) .next =
      some (stateAt headers (i + 1) false, some (block, step validate block header)) := by
  dsimp only
  apply nextAt
  · simp [source]
  · rw [publishedExact, List.getElem?_map, List.getElem?_take_of_lt delivered, source]
    rfl

theorem pendingAfterStop (genesis : Nat) (count : α → Nat) (wins : Nat)
    (rows : List (α × Option ε)) (i : Nat) (warm : Bool)
    (validate : α → Option ε) (op : Op) (notSent : wins ≤ i) (valid : i < rows.length) :
    run validate (rows.map Prod.fst)
      (stateAt (published (forward genesis count wins rows)) i warm) op = none := by
  apply missingResult
  · simpa
  · rw [(fitsOutputBuffer _ _ _ _).1]
    omega

theorem scheduleAndIterate (genesis : Nat) (count : α → Nat) (rows : List (α × Option ε))
    (validate : α → Option ε) (ops : List Op) :
    trace validate (rows.map Prod.fst)
      (start (published (forward genesis count rows.length rows))) ops =
      some (cursor rows (expected validate rows ⟨0, false⟩ ops).1,
        (expected validate rows ⟨0, false⟩ ops).2) := by
  rw [publishedExact, List.take_length, fromStart]

-- The task queue carries suffixes. A worker starts at the head of
-- its suffix and walks by the number of tasks.
theorem taskFormula (threads txs : Nat) :
    taskCount threads txs = min threads ((txs + 3) / 4) := by
  unfold taskCount
  split <;> try omega
  split <;> omega

theorem taskSlotInRange (txs stride task round : Nat) :
    taskSlot stride task round < txs ↔ stride * round < txs - task := by
  unfold taskSlot
  omega

theorem taskBounds (threads txs : Nat) (workers : 0 < threads) (active : 0 < txs) :
    0 < taskCount threads txs ∧ taskCount threads txs ≤ threads ∧
    taskCount threads txs ≤ txs := by
  unfold taskCount
  split <;> try omega
  split <;> omega

theorem taskCoordinates (stride task round : Nat) (h : task < stride) :
    taskSlot stride task round % stride = task ∧ taskSlot stride task round / stride = round := by
  have pos : 0 < stride := by omega
  unfold taskSlot
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,
    Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt h, Nat.zero_add]
  exact ⟨rfl, rfl⟩

theorem taskPartition (threads txs i : Nat) (workers : 0 < threads) (member : i < txs) :
    let k := taskCount threads txs
    i % k < k ∧ taskSlot k (i % k) (i / k) = i ∧
    ∀ task round, task < k → taskSlot k task round = i →
      task = i % k ∧ round = i / k := by
  let k := taskCount threads txs
  have pos : 0 < k := (taskBounds threads txs workers (by omega)).1
  refine ⟨Nat.mod_lt i pos, Nat.mod_add_div i k, ?_⟩
  intro task round lt eq
  have pair := taskCoordinates k task round lt
  rw [eq] at pair
  exact ⟨pair.1.symm, pair.2.symm⟩

end Ghost.Iteration

#print axioms Ghost.Iteration.scheduleIff
#print axioms Ghost.Iteration.errorBypassesRecovery
#print axioms Ghost.Iteration.emptyBypassesRecovery
#print axioms Ghost.Iteration.recoverBeforePublish
#print axioms Ghost.Iteration.forwardPrefix
#print axioms Ghost.Iteration.orderedHandoff
#print axioms Ghost.Iteration.publishedExact
#print axioms Ghost.Iteration.requestsExact
#print axioms Ghost.Iteration.fitsOutputBuffer
#print axioms Ghost.Iteration.deliveredStep
#print axioms Ghost.Iteration.pendingAfterStop
#print axioms Ghost.Iteration.scheduleAndIterate
#print axioms Ghost.Iteration.taskFormula
#print axioms Ghost.Iteration.taskSlotInRange
#print axioms Ghost.Iteration.taskBounds
#print axioms Ghost.Iteration.taskCoordinates
#print axioms Ghost.Iteration.taskPartition
