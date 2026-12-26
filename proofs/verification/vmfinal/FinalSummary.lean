import FinalComposition

namespace Ghost.VMFinal

open Ghost.StateFinal (Backend)

-- A transaction's charged gas and logs must appear in the observed
-- receipts in precisely the same order, even on failed calls.
theorem receiptLists (source : Backend) (p : Layout) (db : Accounts) (rows : List Item) :
    (reports source p db rows).map Observed.charged = rows.map (Item.price p) ∧
    (reports source p db rows).map (fun o => o.logs.length) = rows.map (Item.logCount p) := by
  induction rows generalizing db with
  | nil => exact ⟨rfl,rfl⟩
  | cons i rest ih =>
    obtain ⟨one,two⟩ := ih (i.write source p db)
    exact ⟨congrArg (List.cons (i.price p)) one,congrArg (List.cons (i.logCount p)) two⟩

structure Summary where
  payer : Nat
  beneficiary : Nat
  pool : Nat
  used : Nat
  index : Nat
  parent : Cache
  peer : Cache
  deriving DecidableEq, Repr

def summarize (source : Backend) (s : Cursor) (db : Accounts) : Summary :=
  ⟨s.payer,s.beneficiary,s.pool,s.used,s.index,probe source db.parent,probe source db.peer⟩

def outcome (o : Observed) : Summary :=
  ⟨o.payer,o.beneficiary,o.pool,o.cumulative,o.nonce,o.parent.next,o.peer.next⟩

def finish (start : Summary) (seen : List Observed) := seen.foldl (fun _ o => outcome o) start

theorem finished (source : Backend) (p : Layout) (s : Cursor) (db : Accounts) (rows : List Item) :
    finish (summarize source s db) (reports source p db rows) =
    summarize source (last p s rows) (storeAll source p db rows) := by
  induction rows generalizing s db with
  | nil => rfl
  | cons i rest ih => exact ih (i.after p) (i.write source p db)

structure Replay (p : Layout) (s : Cursor) (xs : List Message) (seen : List Observed)
    (rows : List Item) : Prop where
  run : many p s xs = some rows
  inputs : rows.map Item.msg = xs
  seenAll : reports .trie p (boot s.images) rows = seen
  steps : ∀ source, Follows source p s (boot s.images) rows

variable {p : Layout} {s : Cursor} {xs : List Message} {seen : List Observed} {rows : List Item}

theorem correspondence (bounds : Within p s) (tested : compare p s xs seen) :
    ∃ rows, Replay p s xs seen rows := by
  unfold compare at tested
  split at tested
  · contradiction
  next rows equal =>
    have validated := fun source => processed source bounds (booted _) equal
    exact ⟨rows,equal,(validated .trie).1,of_decide_eq_true tested,fun source => (validated source).2⟩

theorem Replay.determined (r : Replay p s xs seen rows) {ys : List Message} {other : List Item}
    (same : ys.map input = xs.map input) (played : many p s ys = some other) :
    ys = xs ∧ other = rows := unique same played r.run

theorem Replay.result (r : Replay p s xs seen rows) :
    summarize .trie (last p s rows) (storeAll .trie p (boot s.images) rows) =
    finish (summarize .trie s (boot s.images)) seen := by
  rw [← r.seenAll,finished]

theorem Replay.totals (r : Replay p s xs seen rows) (limits : Within p s) :
    (last p s rows).used = s.used + (seen.map Observed.charged).sum ∧
    (last p s rows).pool + (seen.map Observed.charged).sum = s.pool ∧
    (last p s rows).logs = s.logs + (seen.map (fun o => o.logs.length)).sum ∧
    (seen.map Observed.charged).sum + (rows.map (Item.returned p)).sum =
      (rows.map (Item.spent p)).sum := by
  have receipt := receiptLists .trie p (boot s.images) rows
  rw [← r.seenAll,receipt.1,receipt.2]
  have paid := (r.steps .trie).totals
  exact ⟨paid.used,(r.steps .trie).pool limits,paid.logs,paid.units⟩

theorem burnCharges (p : Layout) (rows : List Item) :
    (rows.map (Item.burn p)).sum = (rows.map (Item.price p)).sum * p.context.baseFee := by
  induction rows with
  | nil => simp
  | cons i rest ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.add_mul,ih]
    rfl

theorem Replay.conservation (r : Replay p s xs seen rows) :
    (last p s rows).payer + (last p s rows).beneficiary +
      (seen.map Observed.charged).sum * p.context.baseFee = s.payer + s.beneficiary := by
  rw [← r.seenAll,(receiptLists .trie p (boot s.images) rows).1,← burnCharges]
  exact (r.steps .trie).totals.cash

end Ghost.VMFinal

#print axioms Ghost.VMFinal.receiptLists
#print axioms Ghost.VMFinal.finished
#print axioms Ghost.VMFinal.correspondence
#print axioms Ghost.VMFinal.Replay.determined
#print axioms Ghost.VMFinal.Replay.result
#print axioms Ghost.VMFinal.Replay.totals
#print axioms Ghost.VMFinal.burnCharges
#print axioms Ghost.VMFinal.Replay.conservation
