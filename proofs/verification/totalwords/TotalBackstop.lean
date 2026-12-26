import TotalStream
import TotalSupply
import TotalPersistence

namespace Ghost.TotalWords

open Ghost.Supply (Branch)
open Ghost.Opening (Holder Wallets totalOf)
open Ghost.Emission (Profile)

variable {xs : List Holder} {start : Wallets} {n : Nat} {s : Supply.State} {p : Profile}

theorem retainedGuard (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (path : Branch p xs start n s) (a : Store) (eq : book a = s.pool) :
    (book a).outgoing ≤ (book a).incoming ∧ Escrow.value (book a) < limit := by
  have valid := (Supply.completeSupply keys cap path).1
  have bound := valid.bound
  unfold Supply.stock at bound
  rw [eq]
  exact ⟨valid.backed.covered, by unfold limit; omega⟩

/-- A suffix of only reveal counter checks and postings, at a retained
    prefix. Non-counter acceptance and any intervening deposits are outside
    this equivalence. Equality with the entire budget is allowed. -/
theorem retainedBudget (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (path : Branch p xs start n s) (a : Store) (eq : book a = s.pool)
    (rs : List Reveal) (width : ∀ r ∈ rs, r.width) :
    ∃ v, hidden a = some v ∧ ((∃ t, Process a rs t) ↔ volume rs ≤ value v) := by
  obtain ⟨safe, total⟩ := retainedGuard keys cap path a eq
  obtain ⟨v, old, amount⟩ := hiddenCovered a safe
  exact ⟨v, old, (exactBudget safe total width).trans (by omega)⟩

theorem exactRemaining (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (path : Branch p xs start n s) (a t : Store) (eq : book a = s.pool)
    (rs : List Reveal) (run : Process a rs t) :
    ∃ x y, hidden a = some x ∧ hidden t = some y ∧
      value y + volume rs = value x ∧
      value (held t) = value (held a) + reserved rs ∧
      value y + value (held t) + removed rs = value x + value (held a) := by
  obtain ⟨safe, total⟩ := retainedGuard keys cap path a eq
  obtain ⟨x, old, hx⟩ := hiddenCovered a safe
  obtain ⟨y, after, debit, esc⟩ := exactDebit a t rs x old total run
  obtain ⟨ok, _, _, _, sheet⟩ := balance safe total run
  have hy := (hiddenBound _ _ after).1
  refine ⟨x,y,old,after,debit,esc,?_⟩
  rw [(totalsExact a).2.2, (totalsExact t).2.2]
  unfold Escrow.value at sheet
  omega

theorem exhausted (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (path : Branch p xs start n s) (a t : Store) (eq : book a = s.pool)
    (rs : List Reveal) (run : Process a rs t)
    (all : volume rs = s.pool.incoming - s.pool.outgoing)
    (r : Reveal) (width : r.width) (positive : 0 < r.amount) : ¬ r.gate t := by
  obtain ⟨safe, total⟩ := retainedGuard keys cap path a eq
  obtain ⟨_, inEq, outEq, _⟩ := balance safe total run
  rw [revealGate t r width, inEq, outEq, eq, all]
  rw [eq] at safe
  omega

theorem retainedClean (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (path : Branch p xs start n s) :
    ∃ ps a, execute none ps = some a ∧ ∀ eligible, book (cleaned a eligible) = s.pool := by
  obtain ⟨ps,a,done,eq⟩ := branchStorage keys cap path
  have safe := afterProgram none a ps (fun _ => rfl) done
  exact ⟨ps,a,done,fun eligible => (afterCleanup a eligible safe).trans eq⟩

#print axioms retainedGuard
#print axioms retainedBudget
#print axioms exactRemaining
#print axioms exhausted
#print axioms retainedClean

end Ghost.TotalWords
