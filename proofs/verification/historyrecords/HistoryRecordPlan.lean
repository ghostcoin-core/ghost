import HistoryRecordRun

namespace Ghost.HistoryRecords

-- A source location and its exact projected operation identify a
-- returned record. Payload reconstruction may be any stable function
-- of this pair. Errors carry the first pair of receipt and log indices.
structure Output where
  source : Entry
  part : Part
  deriving DecidableEq

inductive Result where
  | records (out : List Output)
  | error (receipt index : Nat)
  deriving DecidableEq

def before (out : List Output) : Result → Result
  | .records rows => .records (out ++ rows)
  | .error i j => .error i j

def emit (x : Entry) (ps : List Part) := ps.map (Output.mk x)

def original : Tape → Result
  | [] => .records []
  | none::xs => original xs
  | some x::xs =>
    match route x.header with
    | none => .error x.receipt x.index
    | some ps => before (emit x ps) (original xs)

-- A slice may grow to an implementation-specific capacity. The only
-- bound needed is room for all the requested entries.
structure Growth where
  extend : Nat → Nat → Nat
  enough : ∀ old needed, needed ≤ extend old needed

def ensure (g : Growth) (available needed : Nat) :=
  if needed ≤ available then available else g.extend available needed

structure Buffer where
  rows : List Output
  capacity : Nat

def empty : Buffer := ⟨[],0⟩

def reserve (g : Growth) (b : Buffer) (seen : List Entry) : Buffer :=
  let more := space seen
  if grow more then ⟨b.rows,ensure g b.capacity (b.rows.length+more)⟩ else b

def push (g : Growth) (b : Buffer) (rows : List Output) : Buffer :=
  ⟨b.rows ++ rows,ensure g b.capacity (b.rows.length + rows.length)⟩

structure Attempt where
  result : Result
  scans : List (List Entry)
  deriving DecidableEq

def consume (g : Growth) : Buffer → Tape → Attempt
  | b,[] => ⟨.records b.rows,[]⟩
  | b,none::xs => consume g b xs
  | b,some x::xs =>
    if ignored x.header then consume g b xs
    else
      let asked := plan b.rows.length b.capacity
      let scan := inspected 0 0 (some x::xs)
      let ready := if asked then reserve g b scan else b
      let rest := match route x.header with
        | none => Attempt.mk (.error x.receipt x.index) []
        | some ps => consume g (push g ready (emit x ps)) xs
      if asked then {rest with scans := scan::rest.scans} else rest

theorem preserve (g : Growth) (b : Buffer) (seen : List Entry) :
    (reserve g b seen).rows = b.rows := by
  unfold reserve
  dsimp only
  split <;> rfl

theorem concatenate (first second : List Output) (rest : Result) :
    before first (before second rest) = before (first ++ second) rest := by
  cases rest <;> simp [before]

theorem sameResult (g : Growth) (b : Buffer) (xs : Tape) :
    (consume g b xs).result = before b.rows (original xs) := by
  induction xs generalizing b with
  | nil => simp [consume,original,before]
  | cons x xs ih =>
    cases x with
    | none => exact ih b
    | some x =>
      rw [consume,original]
      cases skip : ignored x.header with
      | true =>
        rw [ignoredOutput _ skip]
        simp [ih,emit,concatenate]
      | false =>
        cases value : route x.header with
        | none => cases plan b.rows.length b.capacity <;> rfl
        | some ps =>
          cases requested : plan b.rows.length b.capacity <;>
            simp [ih,push,preserve,concatenate]

theorem originalOrder (g : Growth) (xs : Tape) :
    (consume g empty xs).result = original xs := by
  rw [sameResult]
  cases original xs <;> simp [before,empty]

theorem payloads {α : Type} (build : Output → α) (g : Growth) (xs : Tape) (expected : List Output)
    (ok : original xs = .records expected) :
    ∃ out, (consume g empty xs).result = .records out ∧ out.map build = expected.map build :=
  ⟨expected,(originalOrder g xs).trans ok,rfl⟩

theorem firstError (g : Growth) (xs : Tape) (i j : Nat) (bad : original xs = .error i j) :
    (consume g empty xs).result = .error i j := by
  rw [originalOrder,bad]

theorem noTreeLogs (g : Growth) (xs : Tape)
    (skip : ∀ e, some e ∈ xs → ignored e.header = true) :
    consume g empty xs = ⟨.records [],[]⟩ := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have later := ih (fun e mem => skip e (List.mem_cons_of_mem _ mem))
    cases a with
    | none => exact later
    | some e =>
      rw [consume,if_pos (skip e (by simp)),later]

#print axioms preserve
#print axioms concatenate
#print axioms sameResult
#print axioms originalOrder
#print axioms payloads
#print axioms firstError
#print axioms noTreeLogs

end Ghost.HistoryRecords
