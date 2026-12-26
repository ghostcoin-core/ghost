import AncestorSend

namespace Ghost.Ancestors
open Ghost.Routing

theorem canonicalReuse (head : UInt64) (b : Candidate) (c : Cursor) (entry : Canonical)
    (below : b.link.block.key.height ≤ head) (found : b.canonical = some entry)
    (same : entry.hash = b.link.block.key.hash) :
    visit head c b = ⟨[.canonicalTd b.link.block.key],
      .ready ⟨c.index + 1, entry.storedTd, c.last, b.link.block.key⟩⟩ := by
  simp [visit, classify, below, found, same]

theorem conflictingRoot (head : UInt64) (b : Candidate) (c : Cursor) (entry : Canonical)
    (below : b.link.block.key.height ≤ head) (found : b.canonical = some entry)
    (other : entry.hash ≠ b.link.block.key.hash) (same : entry.root = b.link.block.root) :
    visit head c b = ⟨[], .fail ⟨c.index, some repeatedRoot⟩⟩ := by
  simp [visit, classify, below, found, other, same]

theorem beyondHead (head : UInt64) (b : Candidate) (higher : head < b.link.block.key.height) :
    classify head b = .extend := by
  simp [classify, UInt64.not_le.mpr higher]

theorem readParentTd (c : Cursor) (b : Candidate) (need : c.td = none)
    (fresh : b.known = false) (running : b.writeStopped = false) :
    (extend c b).actions = [.parentTd (predecessor b.link.block),
      .write b.link.block.key (b.parentTd + b.difficulty)] := by
  simp [extend, need, running, fresh, log]

theorem carryTd (c : Cursor) (b : Candidate) (td : Nat) (known : c.td = some td)
    (fresh : b.known = false) (running : b.writeStopped = false) :
    (extend c b).actions = [.write b.link.block.key (td + b.difficulty)] := by
  simp [extend, known, running, fresh, log]

theorem storedNoWrite (c : Cursor) (b : Candidate) (known : b.known = true) :
    extend c b = ⟨if c.td.isNone then [.parentTd (predecessor b.link.block)] else [],
      .ready ⟨c.index + 1, some (c.td.getD b.parentTd + b.difficulty),
        b.link.block.key, b.link.block.key⟩⟩ := by
  simp [extend, known, log]

theorem writeInterrupted (c : Cursor) (b : Candidate) (fresh : b.known = false)
    (stop : b.writeStopped = true) :
    extend c b = ⟨if c.td.isNone then [.parentTd (predecessor b.link.block)] else [],
      .fail ⟨c.index, some interrupted⟩⟩ := by
  simp [extend, stop, fresh, log]

def advanceTd (head : UInt64) (td : Option Nat) (b : Candidate) : Option Nat :=
  match classify head b with
  | .reuse stored => stored
  | _ => some (td.getD b.parentTd + b.difficulty)

def updatedLast (head : UInt64) (b : Candidate) : Bool := decide (classify head b = .extend)

def recent (xs : List Candidate) (fallback : Key) : Key :=
  (xs.getLast?.map (fun b => b.link.block.key)).getD fallback

-- The reorg decision uses the latest non-reused block or the initial
-- block if none qualified. The header search uses the latest visited one.
def after (head : UInt64) (c : Cursor) (xs : List Candidate) : Cursor :=
  ⟨c.index + xs.length, xs.foldl (advanceTd head) c.td,
    recent (xs.filter (updatedLast head)) c.last, recent xs c.previous⟩

theorem recentCons (b : Candidate) (xs : List Candidate) (fallback : Key) :
    recent (b :: xs) fallback = recent xs b.link.block.key := by
  unfold recent
  rw [List.getLast?_cons]
  cases xs.getLast? <;> rfl

theorem afterCons (head : UInt64) (c : Cursor) (b : Candidate) (xs : List Candidate) :
    after head c (b :: xs) = after head (after head c [b]) xs := by
  have i : c.index + (b :: xs).length = c.index + 1 + xs.length := by simp; omega
  unfold after
  rw [i, List.filter_cons]
  cases h : updatedLast head b <;> simp [h, recentCons, show ∀ k, recent [] k = k from fun _ => rfl]

def Accept (head : UInt64) (b : Candidate) : Prop :=
  (flags b.err).pruned = true ∧ classify head b ≠ .reject ∧
  (classify head b = .extend → b.known = true ∨ b.writeStopped = false)

theorem visitStep (head : UInt64) (c : Cursor) (b : Candidate) (ok : Accept head b) :
    (visit head c b).out = .ready (after head c [b]) := by
  obtain ⟨_, safe, write⟩ := ok
  cases h : classify head b with
  | reject => exact (safe h).elim
  | reuse td => simp [visit, after, recent, advanceTd, updatedLast, h]
  | extend =>
    rcases write h with known | running
    · simp [visit, after, recent, advanceTd, updatedLast, h, extend, log, known]
    · cases known : b.known <;>
        simp [visit, after, recent, advanceTd, updatedLast, h, extend, log, known, running]

def records (head : UInt64) : Cursor → List Candidate → List Action
  | _, [] => []
  | c, b :: rest => (visit head c b).actions ++ records head (after head c [b]) rest

theorem scanPrefix (head : UInt64) (c : Cursor) (pre rest : List Candidate)
    (accepted : ∀ b ∈ pre, Accept head b) :
    scan head c (pre ++ rest) =
      log (records head c pre) (scan head (after head c pre) rest) := by
  induction pre generalizing c with
  | nil => simp [after, recent, records, log]
  | cons b pre ih =>
    have ok := accepted b (by simp)
    have more := ih (after head c [b]) (fun x h => accepted x (by simp [h]))
    rw [List.cons_append, scan, if_pos ok.1, afterCons]
    simp [visitStep _ _ _ ok, more, records, log]

theorem atFirstOther (head : UInt64) (c : Cursor) (pre : List Candidate) (b : Candidate)
    (rest : List Candidate) (accepted : ∀ x ∈ pre, Accept head x)
    (other : (flags b.err).pruned = false) :
    scan head c (pre ++ b :: rest) = ⟨records head c pre, .ready (after head c pre)⟩ := by
  rw [scanPrefix _ _ _ _ accepted, scan, if_neg (by simp [other])]
  simp [log]

theorem visitFailure (head : UInt64) (c : Cursor) (pre : List Candidate) (b : Candidate)
    (rest : List Candidate) (accepted : ∀ x ∈ pre, Accept head x)
    (pruned : (flags b.err).pruned = true) (answer : Answer)
    (failed : (visit head (after head c pre) b).out = .fail answer) :
    scan head c (pre ++ b :: rest) =
      ⟨records head c pre ++ (visit head (after head c pre) b).actions, .fail answer⟩ := by
  rw [scanPrefix _ _ _ _ accepted, scan, if_pos pruned]
  simp [log, failed]

theorem totalDifficulty (head : UInt64) (xs : List Candidate) (start : Nat)
    (extended : ∀ b ∈ xs, classify head b = .extend) :
    xs.foldl (advanceTd head) (some start) =
      some (start + (xs.map Candidate.difficulty).sum) := by
  induction xs generalizing start with
  | nil => simp
  | cons b xs ih =>
    have step : advanceTd head (some start) b = some (start + b.difficulty) := by
      simp [advanceTd, extended b (by simp)]
    rw [List.foldl_cons, step, ih _ (fun x h => extended x (by simp [h]))]
    simp [Nat.add_assoc]

end Ghost.Ancestors

#print axioms Ghost.Ancestors.canonicalReuse
#print axioms Ghost.Ancestors.conflictingRoot
#print axioms Ghost.Ancestors.beyondHead
#print axioms Ghost.Ancestors.readParentTd
#print axioms Ghost.Ancestors.carryTd
#print axioms Ghost.Ancestors.storedNoWrite
#print axioms Ghost.Ancestors.writeInterrupted
#print axioms Ghost.Ancestors.recentCons
#print axioms Ghost.Ancestors.afterCons
#print axioms Ghost.Ancestors.visitStep
#print axioms Ghost.Ancestors.scanPrefix
#print axioms Ghost.Ancestors.atFirstOther
#print axioms Ghost.Ancestors.visitFailure
#print axioms Ghost.Ancestors.totalDifficulty
