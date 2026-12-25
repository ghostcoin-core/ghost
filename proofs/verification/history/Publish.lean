import Movement

namespace Ghost.History

-- Rows here are successful callbacks. A failed callback, missing link or
-- failed preparation of the next block is recorded separately at the end.
structure Buffer where
  batches : List (List Block) := []
  pending : List Block := []
  deriving DecidableEq, Repr

def Buffer.rows (s : Buffer) := s.batches.flatten ++ s.pending

def flush (s : Buffer) : Buffer :=
  if s.pending = [] then s else { batches := s.batches ++ [s.pending] }

def enqueue (empty : Block → Bool) (s : Buffer) (b : Block) : Buffer :=
  if empty b then
    let next := { s with pending := s.pending ++ [b] }
    if flushNow next.pending.length then flush next else next
  else { batches := (flush s).batches ++ [[b]] }

def stage (empty : Block → Bool) (rows : List Block) :=
  rows.foldl (enqueue empty) ({} : Buffer)

theorem flushContents (s : Buffer) :
    (flush s).batches.flatten = s.rows ∧ (flush s).pending = [] := by
  unfold flush Buffer.rows
  split <;> simp_all

theorem addBlock (empty : Block → Bool) (s : Buffer) (b : Block)
    (room : s.pending.length < window) :
    (enqueue empty s b).rows = s.rows ++ [b] ∧
    (enqueue empty s b).pending.length < window := by
  unfold enqueue
  have pos : 0 < window := by decide
  split
  · dsimp only
    split
    next full =>
      unfold Buffer.rows
      rw [(flushContents _).1, (flushContents _).2]
      simp [Buffer.rows, pos]
    next tailRun =>
      simp only [flushNow, decide_eq_true_eq, List.length_append, List.length_cons,
        List.length_nil] at tailRun
      simp [Buffer.rows]
      omega
  · simp only [Buffer.rows, List.flatten_append, (flushContents s).1]
    simp [pos]

private theorem allBlocks (empty : Block → Bool) (s : Buffer) (xs : List Block)
    (room : s.pending.length < window) :
    (xs.foldl (enqueue empty) s).rows = s.rows ++ xs ∧
    (xs.foldl (enqueue empty) s).pending.length < window := by
  induction xs generalizing s with
  | nil => simp [room]
  | cons b xs ih =>
    obtain ⟨step, bound⟩ := addBlock empty s b room
    obtain ⟨same, last⟩ := ih _ bound
    rw [List.foldl_cons, same, step]
    exact ⟨by simp, last⟩

theorem staged (empty : Block → Bool) (xs : List Block) :
    (stage empty xs).rows = xs ∧ (stage empty xs).pending.length < window := by
  simpa [stage] using allBlocks empty {} xs (by decide)

inductive Exit where
  | ok
  | records
  | header
  | write
  | stale
  deriving DecidableEq, Repr

-- Successful completion, RecordsFunc errors, and nonempty apply errors
-- close the preceding empty run. A missing header or a staging error
-- returns without that flush. A failed batch write is modeled by budget.
def close (s : Buffer) : Exit → Buffer
  | .ok | .records | .stale => flush s
  | .header | .write => s

structure Published where
  status : Exit
  rows : List Block
  heads : List Block
  deriving DecidableEq, Repr

-- Only successful batch writes take effect. budget counts the writes before
-- a failure, or is at least the full number when no write fails.
def publish (initial : List Block) (s : Buffer) (why : Exit) (budget : Nat) : Published :=
  let jobs := (close s why).batches
  let done := jobs.take budget
  ⟨if jobs.length ≤ budget then why else .write,
   initial ++ done.flatten, done.filterMap List.getLast?⟩

theorem failedWrite (initial : List Block) (s : Buffer) (why : Exit) (budget : Nat)
    (fail : budget < (close s why).batches.length) :
    (publish initial s why budget).status = .write ∧
    (publish initial s why budget).rows =
      initial ++ ((close s why).batches.take budget).flatten := by
  simp [publish, Nat.not_le.mpr fail]

private theorem latest (jobs : List (List Block)) :
    jobs.flatten.getLast? = (jobs.filterMap List.getLast?).getLast? := by
  induction jobs with
  | nil => rfl
  | cons group jobs ih =>
    rw [List.flatten_cons, List.getLast?_append, ih, List.filterMap_cons]
    cases e : group.getLast? with
    | none => simp
    | some b =>
      rw [List.getLast?_cons]
      cases (jobs.filterMap List.getLast?).getLast? <;> rfl

theorem publishedHead (initial : List Block) (s : Buffer) (why : Exit) (budget : Nat) :
    let out := publish initial s why budget
    out.rows.getLast? = out.heads.getLast?.or initial.getLast? := by
  simp only [publish, List.getLast?_append, latest]

theorem publishedPrefix (initial : List Block) (s : Buffer) (why : Exit) (budget : Nat) :
    let out := publish initial s why budget
    initial <+: out.rows ∧ out.rows <+: initial ++ s.rows := by
  have intact : (close s why).rows = s.rows := by
    cases why <;> simp [close, Buffer.rows, (flushContents _).1, (flushContents _).2]
    all_goals rfl
  dsimp only [publish]
  refine ⟨List.prefix_append _ _, ?_⟩
  let final := close s why
  let rest := (final.batches.drop budget).flatten ++ final.pending
  refine ⟨rest, ?_⟩
  rw [← intact]
  symm
  change initial ++ final.rows = (initial ++ (final.batches.take budget).flatten) ++ rest
  unfold Buffer.rows rest
  rw [List.append_assoc initial, ← List.append_assoc (final.batches.take budget).flatten _ final.pending,
    ← List.flatten_append, List.take_append_drop]

theorem completedPrefix (initial : List Block) (empty : Block → Bool)
    (xs : List Block) (budget : Nat) (all : (flush (stage empty xs)).batches.length ≤ budget) :
    let out := publish initial (stage empty xs) .ok budget
    out.status = .ok ∧ out.rows = initial ++ xs := by
  simp [publish, close, all, List.take_of_length_le all, (flushContents _).1, (staged empty xs).1]

-- A records failure commits through the parent, including the last short
-- run. At genesis this means no authoritative head.
theorem parentOnError (y : Branch) (n : Nat) (initial : List Block) (s : Buffer) (budget : Nat)
    (throughParent : initial ++ s.rows = branch y n)
    (writes : (flush s).batches.length ≤ budget) :
    let out := publish initial s .records budget
    out.status = .records ∧ out.rows = branch y n ∧
    out.rows.getLast? = if n = 0 then none else some (block y (n-1)) := by
  simp [publish, close, writes, List.take_of_length_le writes, (flushContents s).1, throughParent]
  cases n with
  | zero => rfl
  | succ n => simp [branchHead]

theorem flushFailureWins (initial : List Block) (s : Buffer) (pending : s.pending ≠ []) :
    let out := publish initial s .records s.batches.length
    out.status = .write ∧ out.rows = initial ++ s.batches.flatten := by
  simp [publish, close, flush, pending, Nat.not_succ_le_self]

theorem headerKeepsWrites (initial : List Block) (s : Buffer) (budget : Nat)
    (enough : s.batches.length ≤ budget) :
    let out := publish initial s .header budget
    out.status = .header ∧ out.rows = initial ++ s.batches.flatten := by
  simp [publish, close, enough, List.take_of_length_le enough]

end Ghost.History

#print axioms Ghost.History.flushContents
#print axioms Ghost.History.addBlock
#print axioms Ghost.History.staged
#print axioms Ghost.History.failedWrite
#print axioms Ghost.History.publishedHead
#print axioms Ghost.History.publishedPrefix
#print axioms Ghost.History.completedPrefix
#print axioms Ghost.History.parentOnError
#print axioms Ghost.History.flushFailureWins
#print axioms Ghost.History.headerKeepsWrites
