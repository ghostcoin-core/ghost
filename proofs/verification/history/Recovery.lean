import Publish

namespace Ghost.History

private theorem prefixOfBranch {rows : List Block} {y : Branch} {count : Nat}
    (kept : rows <+: branch y count) :
    rows.length ≤ count ∧ rows = branch y rows.length := by
  have bound : rows.length ≤ count := by simpa [branch] using kept.length_le
  obtain ⟨rest, eq⟩ := kept
  have take : (branch y count).take rows.length = rows := by rw [← eq, List.take_left]
  simp only [branch, ← List.map_take, List.take_range, Nat.min_eq_left bound] at take
  exact ⟨bound, take.symm⟩

-- Compose the cursor, rewind and failure proofs. At this point any required
-- reset and revert work has succeeded. The supplied rows are callbacks that
-- succeeded before a stop. The write budget can cut the sequence earlier.
theorem durablePrefix {x y : Branch} {a b : Nat} {parent : Block → Nat}
    (left : Linked parent x a) (right : Linked parent y b) (word : b < 2^64)
    (c : Checks) (read : Block → Bool) (r : Route)
    (chosen : route x y a b c read = r) (progress : r ≠ .stop)
    (initial : List Block) (started : base x a r = some initial)
    (empty : Block → Bool) (rows : List Block) (ordered : rows <+: incoming y b r)
    (why : Exit) (budget : Nat) :
    let out := publish initial (stage empty rows) why budget
    initial <+: out.rows ∧ out.rows <+: branch y (b + 1) ∧
    out.rows = branch y out.rows.length := by
  have ready := matchesRebuild left right word c read r chosen progress
  rw [rebuild _ _ _ _ word, completed, started, Option.map_some] at ready
  have all := Option.some.inj ready
  have p := publishedPrefix initial (stage empty rows) why budget
  rw [(staged _ _).1] at p
  have sub : initial ++ rows <+: branch y (b + 1) := by
    obtain ⟨rest, eq⟩ := ordered
    exact ⟨rest, by rw [List.append_assoc, eq, all]⟩
  have kept := p.2.trans sub
  exact ⟨p.1, kept, (prefixOfBranch kept).2⟩

-- When every write succeeds, the committed rows and the last visible
-- head both match a full replay, including a route with no new writes.
theorem publishedAsFresh {x y : Branch} {a b : Nat} {parent : Block → Nat}
    (left : Linked parent x a) (right : Linked parent y b) (word : b < 2^64)
    (c : Checks) (read : Block → Bool) (r : Route)
    (chosen : route x y a b c read = r) (progress : r ≠ .stop)
    (initial : List Block) (started : base x a r = some initial)
    (empty : Block → Bool) (budget : Nat)
    (writes : (flush (stage empty (incoming y b r))).batches.length ≤ budget) :
    let out := publish initial (stage empty (incoming y b r)) .ok budget
    out.status = .ok ∧ out.rows = branch y (b+1) ∧
    out.heads.getLast?.or initial.getLast? = some (block y b) := by
  have ready := matchesRebuild left right word c read r chosen progress
  rw [rebuild _ _ _ _ word, completed, started, Option.map_some] at ready
  obtain ⟨ok, rows⟩ := completedPrefix initial empty (incoming y b r) budget writes
  rw [Option.some.inj ready] at rows
  refine ⟨ok, rows, ?_⟩
  rw [← publishedHead, rows, branchHead]

-- A fresh lookup on an intact prefix never revisits a block already committed.
theorem resumeCut (y : Branch) (a b : Nat) (le : a ≤ b) :
    let r := route y y a b {} (fun _ => true)
    cut b r = a + 1 ∧ removed y a r = [] ∧ base y a r = some (branch y (a + 1)) := by
  obtain ⟨f, meet, shared, top⟩ := commonGenesis y y (fun _ => true) a b rfl
    (by simp) (by simp)
  have ge := top a ⟨Nat.le_refl _, le, rfl⟩
  have eq : f = a := Nat.le_antisymm shared.1 ge
  subst f
  by_cases same : a = b
  · subst b
    simp [route, Checks.ready, cut, removed, base]
  have ne : block y a ≠ block y b := fun e => same (congrArg Block.number e)
  by_cases next : b = a + 1
  · subst b
    simp [route, Checks.ready, ne, fastLink, backHeight, cut, removed, base]
  have notFast : fastLink a b (y (backHeight b)) (y a) = false := by
    simp [fastLink]
    omega
  have noUndo : revertHeads y a a = [] := by simp [revertOrder]
  simp [route, Checks.ready, ne, notFast, meet, (forkCut a b le).1, removed, base,
    noUndo, rewind]

-- Reopen from the last public head, or rebuild from zero when none exists.
-- Assume healthy preflight, stable links, and the same target branch.
theorem resumeSuffix (y : Branch) (b : Nat) (word : b < 2^64)
    (rows : List Block) (kept : rows <+: branch y (b+1)) :
    let a := rows.length - 1
    let r := route y y a b { head := !rows.isEmpty } (fun _ => true)
    cut b r = rows.length ∧ removed y a r = [] ∧ base y a r = some rows ∧
    rows ++ incoming y b r = branch y (b + 1) := by
  obtain ⟨bound, eq⟩ := prefixOfBranch kept
  let a := rows.length - 1
  let r := route y y a b { head := !rows.isEmpty } (fun _ => true)
  have data : cut b r = rows.length ∧ removed y a r = [] ∧ base y a r = some rows := by
    cases rows with
    | nil => simp [r, route, Checks.ready, cut, removed, base]
    | cons row tail =>
      have le : tail.length ≤ b := by simpa using bound
      have p := resumeCut y tail.length b le
      simp only [List.length_cons] at eq
      simpa only [r, a, List.length_cons, Nat.add_sub_cancel, List.isEmpty_cons,
        Bool.not_false, ← eq] using p
  refine ⟨data.1, data.2.1, data.2.2, ?_⟩
  have join := appendRange y b r word (by rw [data.1]; exact bound)
  rw [data.1, ← eq] at join
  exact join

-- A public Sync call retries exactly the stale class, with a fresh reset.
-- A stale result of this second attempt is returned unchanged.
def finish (first retry : Published) : Published :=
  if first.status = .stale then retry else first

theorem oneRebuild (first retry : Published) (stale : first.status = .stale) :
    finish first retry = retry := by simp [finish, stale]

theorem ordinaryError (first retry : Published)
    (normal : first.status = .records ∨ first.status = .header ∨ first.status = .write) :
    finish first retry = first := by rcases normal with e | e | e <;> simp [finish, e]

-- The first reset Write deletes the head and both index flags. Later batches
-- delete only other keys. Their contents, including leftover block entries,
-- are deliberately opaque. The first Write must have taken effect.
structure ResetState (α : Type) where
  head : Option Block
  tagged : Bool
  marked : Bool
  contents : α

def invalidate {α : Type} (s : ResetState α) : ResetState α :=
  { s with head := none, tagged := false, marked := false }

def clearBatches {α : Type} (s : ResetState α) (jobs : List (α → α)) : ResetState α :=
  jobs.foldl (fun acc sweep => { acc with contents := sweep acc.contents }) s

theorem interruptedReset {α : Type} (s : ResetState α) (finished : List (α → α))
    (x y : Branch) (a b : Nat) (read : Block → Bool) (layout : Bool) :
    let next := clearBatches (invalidate s) finished
    next.head = none ∧ next.tagged = false ∧ next.marked = false ∧
    route x y a b ⟨next.head.isSome, next.tagged, next.marked, layout⟩ read = .rebuild := by
  induction finished generalizing s with
  | nil => simp [clearBatches, invalidate, route, Checks.ready]
  | cons f jobs ih => exact ih { s with contents := f s.contents }

end Ghost.History

#print axioms Ghost.History.durablePrefix
#print axioms Ghost.History.publishedAsFresh
#print axioms Ghost.History.resumeCut
#print axioms Ghost.History.resumeSuffix
#print axioms Ghost.History.oneRebuild
#print axioms Ghost.History.ordinaryError
#print axioms Ghost.History.interruptedReset
