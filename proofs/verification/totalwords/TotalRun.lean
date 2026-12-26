import TotalPost

namespace Ghost.TotalWords

/-- The inner optional value distinguishes an absent account from an
    existing one. The outer option represents the first failing helper. -/
def execute (s : Store) : List Posting → Option Store
  | [] => some s
  | p :: ps => (action s p).bind (fun a => execute (some a) ps)

def ledger (b : Escrow.Book) : List Posting → Option Escrow.Book
  | [] => some b
  | p :: ps => (ideal b p).bind (fun c => ledger c ps)

def settle (keep : Bool) (s : Store) (ps : List Posting) : Store :=
  if keep then (execute s ps).getD s else s

theorem runResult (s : Store) (ps : List Posting) :
    (execute s ps).map book = ledger (book s) ps := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [execute, ledger, ← actionResult]
    cases action s p with
    | none => rfl
    | some a => exact ih (some a)

theorem executeAppend (s : Store) (xs ys : List Posting) :
    execute s (xs ++ ys) = (execute s xs).bind (fun a => execute a ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    rw [List.cons_append, execute, execute]
    cases action s p with
    | none => rfl
    | some a => exact ih _

theorem ledgerAppend (b : Escrow.Book) (xs ys : List Posting) :
    ledger b (xs ++ ys) = (ledger b xs).bind (fun c => ledger c ys) := by
  induction xs generalizing b with
  | nil => rfl
  | cons p xs ih =>
    rw [List.cons_append, ledger, ledger]
    cases ideal b p with
    | none => rfl
    | some c => exact ih _

theorem success (s : Store) (ps : List Posting) (b : Escrow.Book) :
    ledger (book s) ps = some b ↔ ∃ t, execute s ps = some t ∧ book t = b := by
  rw [← runResult]
  cases execute s ps <;> simp

theorem stop (s : Store) (ps : List Posting) :
    execute s ps = none ↔ ledger (book s) ps = none := by
  rw [← runResult]
  cases execute s ps <;> simp

theorem settledResult (s : Store) (ps : List Posting) (keep : Bool) :
    book (settle keep s ps) =
      if keep then (ledger (book s) ps).getD (book s) else book s := by
  rw [← runResult]
  cases keep <;> cases h : execute s ps <;> simp [settle, h]

theorem failedPrefix (s : Store) (xs ys : List Posting)
    (failed : ledger (book s) xs = none) : settle true s (xs ++ ys) = s := by
  simp only [settle, executeAppend, (stop s xs).mpr failed]
  rfl

theorem discard (s : Store) (ps : List Posting) : settle false s ps = s := rfl

#print axioms runResult
#print axioms executeAppend
#print axioms ledgerAppend
#print axioms success
#print axioms stop
#print axioms settledResult
#print axioms failedPrefix
#print axioms discard

end Ghost.TotalWords
