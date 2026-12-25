import IterationForward

namespace Ghost.Iteration
variable {α ε : Type}

-- Split a completed prefix from any subsequent operations. If a later
-- request is still pending, the combined trace is also pending.
theorem traceAfter (validate : α → Option ε) (blocks : List α)
    (before after : Cursor ε) (ops rest : List Op) (answers : List (Reply α ε))
    (finished : trace validate blocks before ops = some (after, answers)) :
    trace validate blocks before (ops ++ rest) =
      (trace validate blocks after rest).map fun r => (r.1, answers ++ r.2) := by
  induction ops generalizing before answers with
  | nil =>
    simp [trace] at finished
    rcases finished with ⟨rfl, rfl⟩
    simp
  | cons op ops ih =>
    cases h : run validate blocks before op with
    | none => simp [trace, h] at finished
    | some next =>
      rcases next with ⟨it, reply⟩
      cases tail : trace validate blocks it ops with
      | none => simp [trace, h, tail] at finished
      | some done =>
        rcases done with ⟨last, returned⟩
        simp [trace, h, tail] at finished
        rcases finished with ⟨rfl, rfl⟩
        simp [trace, h, ih _ _ tail]
        cases trace validate blocks last rest <;> rfl

-- Each block gets the chosen number of peeks followed by exactly one next.
def calls (peeks : Nat) : Nat → List Op
  | 0 => []
  | n + 1 => (List.replicate peeks .peek ++ [.next]) ++ calls peeks n

def replies (validate : α → Option ε) (peeks : Nat) (row : α × Option ε) :
    List (Reply α ε) :=
  List.replicate peeks (some (row.1, ⟨row.2, false⟩)) ++ [some (row.1, step validate row.1 row.2)]

theorem scanSuffix (validate : α → Option ε) (peeks : Nat)
    (pre pending tail : List (α × Option ε)) :
    let sent := pre ++ pending
    let headers := sent.map Prod.snd
    trace validate ((sent ++ tail).map Prod.fst) (stateAt headers pre.length false)
      (calls peeks pending.length) =
      some (stateAt headers sent.length false, pending.flatMap (replies validate peeks)) := by
  induction pending generalizing pre with
  | nil => simp [trace, calls]
  | cons row pending ih =>
    rcases row with ⟨block, header⟩
    let sent := pre ++ (block, header) :: pending
    have hb : ((sent ++ tail).map Prod.fst)[pre.length]? = some block := by
      simp [sent]
    have hh : (sent.map Prod.snd)[pre.length]? = some header := by
      simp [sent]
    have read := repeatedPeeks validate _ _ _ peeks false _ _ hb hh
    dsimp only
    rw [List.length_cons, calls, traceAfter _ _ _ _ _ _ _ read]
    have more := ih (pre ++ [(block, header)])
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at more
    simp only [sent, List.append_assoc, List.length_append, List.length_cons, more, Option.map_some,
      List.flatMap_cons, replies]

theorem consumePublished (genesis : Nat) (count : α → Nat) (rows : List (α × Option ε))
    (wins peeks : Nat) (validate : α → Option ε) :
    let sent := rows.take wins
    let headers := published (forward genesis count wins rows)
    trace validate (rows.map Prod.fst) (start headers) (calls peeks sent.length) =
      some (⟨sent.length, headers, []⟩, sent.flatMap (replies validate peeks)) := by
  dsimp only
  rw [publishedExact, startAtZero]
  have read := scanSuffix validate peeks [] (rows.take wins) (rows.drop wins)
  simp only [List.nil_append, List.take_append_drop, List.length_nil] at read
  rw [read, exhaustedCache _ _ _ (by simp)]

theorem noExtraReply (genesis : Nat) (count : α → Nat) (rows : List (α × Option ε))
    (wins peeks : Nat) (validate : α → Option ε) (op : Op) (stopped : wins < rows.length) :
    let sent := rows.take wins
    let headers := published (forward genesis count wins rows)
    trace validate (rows.map Prod.fst) (start headers) (calls peeks sent.length ++ [op]) = none := by
  dsimp only
  have read := consumePublished genesis count rows wins peeks validate
  dsimp only at read
  rw [traceAfter _ _ _ _ _ _ _ read]
  have wait := pendingAfterStop genesis count wins rows wins false validate op (by omega) stopped
  rw [exhaustedCache _ _ _ (by rw [publishedExact]; simp; omega)] at wait
  simp [trace, Nat.min_eq_left (Nat.le_of_lt stopped), wait]

end Ghost.Iteration

#print axioms Ghost.Iteration.traceAfter
#print axioms Ghost.Iteration.scanSuffix
#print axioms Ghost.Iteration.consumePublished
#print axioms Ghost.Iteration.noExtraReply
