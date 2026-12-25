import IterationCache

namespace Ghost.Iteration
variable {α ε : Type}

-- The concrete interpreter uses the cache, unread results and one
-- operation at a time. It suspends if a requested handoff is missing.
def trace (validate : α → Option ε) (chain : List α) :
    Cursor ε → List Op → Option (Cursor ε × List (Reply α ε))
  | it, [] => some (it, [])
  | it, op :: ops => do
    let (it', answer) ← run validate chain it op
    let (last, answers) ← trace validate chain it' ops
    some (last, answer :: answers)

-- Independent specification using random access to an ordered list of
-- paired inputs. No cache, queue or separate arrival mechanism here.
structure Point where
  index : Nat
  warm : Bool
deriving DecidableEq, Repr

def move (n : Nat) (p : Point) : Op → Point
  | .peek => ⟨p.index, true⟩
  | .next => ⟨min (p.index + 1) (n + 1), false⟩

def answerAt (validate : α → Option ε) (rows : List (α × Option ε)) (i : Nat) (op : Op) :
    Reply α ε :=
  rows[i]?.map fun (block, header) =>
    if op = .next ∧ header.isNone then (block, ⟨validate block, true⟩)
    else (block, ⟨header, false⟩)

def expected (validate : α → Option ε) (rows : List (α × Option ε)) :
    Point → List Op → Point × List (Reply α ε)
  | p, [] => (p, [])
  | p, op :: ops =>
    let rest := expected validate rows (move rows.length p op) ops
    (rest.1, answerAt validate rows p.index op :: rest.2)

def cursor (rows : List (α × Option ε)) (p : Point) : Cursor ε :=
  stateAt (rows.map Prod.snd) p.index p.warm

theorem referenceStep (validate : α → Option ε) (rows : List (α × Option ε))
    (p : Point) (op : Op) :
    run validate (rows.map Prod.fst) (cursor rows p) op =
      some (cursor rows (move rows.length p op), answerAt validate rows p.index op) := by
  by_cases h : p.index < rows.length
  · rcases hrow : rows[p.index] with ⟨block, header⟩
    have entry : rows[p.index]? = some (block, header) := by
      rw [List.getElem?_eq_getElem h, hrow]
    have hb : (rows.map Prod.fst)[p.index]? = some block := by simp [entry]
    have hh : (rows.map Prod.snd)[p.index]? = some header := by simp [entry]
    cases op with
    | peek =>
      rw [cursor, peekAt _ _ _ _ _ _ _ hb hh]
      simp [answerAt, entry, cursor, move]
    | next =>
      rw [cursor, nextAt _ _ _ _ _ _ _ hb hh]
      have small : p.index + 1 ≤ rows.length + 1 := by omega
      cases header <;> simp [answerAt, entry, cursor, move, Nat.min_eq_left small, step]
  · have bound := Nat.le_of_not_gt h
    have headers : (rows.map Prod.snd).length ≤ p.index := by simpa
    have done : (rows.map Prod.fst).length ≤ (cursor rows p).offset := by
      rw [List.length_map]
      exact bound
    cases op with
    | peek =>
      rw [peekEnd _ _ _ done]
      simp [answerAt, List.getElem?_eq_none bound, cursor, move, exhaustedCache _ _ _ headers]
    | next =>
      rw [nextEnd _ _ _ done]
      have closed : (rows.map Prod.snd).length ≤ rows.length + 1 := by simp
      have large : rows.length + 1 ≤ p.index + 1 := by omega
      simp [answerAt, List.getElem?_eq_none bound, cursor, move, Nat.min_eq_right large,
        exhaustedCache _ _ _ headers, exhaustedCache _ _ _ closed]

theorem traceExact (validate : α → Option ε) (rows : List (α × Option ε))
    (p : Point) (ops : List Op) :
    trace validate (rows.map Prod.fst) (cursor rows p) ops =
      some (cursor rows (expected validate rows p ops).1, (expected validate rows p ops).2) := by
  induction ops generalizing p with
  | nil => rfl
  | cons op ops ih =>
    simp [trace, referenceStep, ih, expected]

theorem fromStart (validate : α → Option ε) (rows : List (α × Option ε)) (ops : List Op) :
    trace validate (rows.map Prod.fst) (start (rows.map Prod.snd)) ops =
      some (cursor rows (expected validate rows ⟨0, false⟩ ops).1,
        (expected validate rows ⟨0, false⟩ ops).2) := by
  rw [startAtZero]
  exact traceExact validate rows ⟨0, false⟩ ops

theorem repeatedPeeks (validate : α → Option ε) (blocks : List α)
    (headers : List (Option ε)) (i repeats : Nat) (warm : Bool)
    (block : α) (header : Option ε)
    (hb : blocks[i]? = some block) (hh : headers[i]? = some header) :
    trace validate blocks (stateAt headers i warm) (List.replicate repeats .peek ++ [.next]) =
      some (stateAt headers (i + 1) false,
        List.replicate repeats (some (block, ⟨header, false⟩)) ++
        [some (block, step validate block header)]) := by
  induction repeats generalizing warm with
  | zero => simp [trace, nextAt _ _ _ _ _ _ _ hb hh]
  | succ n ih => simp [List.replicate_succ, trace, peekAt _ _ _ _ _ _ _ hb hh, ih]

theorem offsetExact (validate : α → Option ε) (rows : List (α × Option ε))
    (p : Point) (ops : List Op) (h : p.index ≤ rows.length + 1) :
    (expected validate rows p ops).1.index =
      min (p.index + ops.count .next) (rows.length + 1) := by
  induction ops generalizing p with
  | nil => simp [expected, Nat.min_eq_left h]
  | cons op ops ih =>
    have bound : (move rows.length p op).index ≤ rows.length + 1 := by
      cases op <;> simp [move] <;> omega
    rw [expected]
    simp only [ih _ bound]
    cases op <;> simp [move] <;> omega

end Ghost.Iteration

#print axioms Ghost.Iteration.referenceStep
#print axioms Ghost.Iteration.traceExact
#print axioms Ghost.Iteration.fromStart
#print axioms Ghost.Iteration.repeatedPeeks
#print axioms Ghost.Iteration.offsetExact
