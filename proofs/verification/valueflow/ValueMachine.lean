import AccountFees
import TotalSupply

namespace Ghost.ValueFlow

open Ghost.Opening (Holder Wallets)
open Ghost.AccountJournal (Work nodeWrite balances)
open Ghost.TotalWords (Store Posting book action)

-- This projection keeps the two sets of writes in their original order.
-- The account journal and the storage counters model distinct fields,
-- including when a storage owner and a value recipient coincide.
structure Machine where
  accounts : Work
  totals : Store

structure View where
  balances : Wallets
  pool : Escrow.Book

def observe (m : Machine) : View := ⟨balances m.accounts, book m.totals⟩

def view (s : Supply.State) : View := ⟨s.accounts,s.pool⟩

inductive Op where
  | add (a : Holder) (n : Nat)
  | sub (a : Holder) (n : Nat)
  | post (p : Posting)
  deriving Repr, DecidableEq

def write (m : Machine) : Op → Option Machine
  | .add a n => some {m with accounts := nodeWrite m.accounts (.add a n)}
  | .sub a n => some {m with accounts := nodeWrite m.accounts (.sub a n)}
  | .post p => (action m.totals p).map fun t => {m with totals := some t}

def checked (b : View) : Op → Option View
  | .add a n =>
    if b.balances a + n < 2^256 then some {b with balances := Opening.credit b.balances a n}
    else none
  | .sub a n =>
    if n ≤ b.balances a ∧ b.balances a < 2^256 then
      some {b with balances := Opening.debit b.balances a n}
    else none
  | .post p => (TotalWords.ideal b.pool p).map fun c => {b with pool := c}

def interpret {α : Type} (step : α → Op → Option α) (b : α) : List Op → Option α
  | [] => some b
  | p :: ps => (step b p).bind fun c => interpret step c ps

abbrev run := interpret write
abbrev inspect := interpret checked

theorem append {α : Type} (step : α → Op → Option α) (b : α) (ps qs : List Op) :
    interpret step b (ps ++ qs) =
    (interpret step b ps).bind fun c => interpret step c qs := by
  induction ps generalizing b with
  | nil => rfl
  | cons p ps ih =>
    rw [List.cons_append,interpret,interpret]
    cases step b p with
    | none => rfl
    | some c => exact ih c

theorem singleton {α : Type} (step : α → Op → Option α) (b : α) (p : Op) :
    interpret step b [p] = step b p := by
  rw [interpret]
  cases step b p <;> rfl

theorem singlePost (m : Machine) (p : Posting) :
    (write m (.post p)).map observe = checked (observe m) (.post p) := by
  simp only [write,checked,observe,← TotalWords.actionResult]
  cases action m.totals p <;> rfl

theorem exactWrite {m : Machine} {p : Op} {b : View}
    (ok : checked (observe m) p = some b) :
    ∃ n, write m p = some n ∧ observe n = b := by
  cases p with
  | post p =>
    rw [← singlePost] at ok
    exact Option.map_eq_some_iff.mp ok
  | add a v =>
    simp only [checked,observe] at ok
    split at ok
    · rename_i room
      cases ok
      refine ⟨_,rfl,?_⟩
      simp only [observe,AccountJournal.addWord _ _ _ room]
    · cases ok
  | sub a v =>
    simp only [checked,observe] at ok
    split at ok
    · rename_i guard
      cases ok
      refine ⟨_,rfl,?_⟩
      simp only [observe,AccountJournal.subWord _ _ _ guard.1 guard.2]
    · cases ok

#print axioms append
#print axioms singleton
#print axioms singlePost
#print axioms exactWrite

end Ghost.ValueFlow
