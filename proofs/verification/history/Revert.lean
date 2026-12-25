import Walk

namespace Ghost.History

-- A successful revert removes the current block and publishes its parent.
-- The physical rollback entry and index changes are abstracted as one commit.
def revertHeads (x : Branch) (fork : Nat) : Nat → List Block
  | 0 => []
  | a + 1 =>
    if revertMore (a + 1) fork then block x a :: revertHeads x fork a else []

def rewind : List Block → List Block → Option (List Block)
  | rows, [] => some rows
  | rows, next :: rest =>
    if rows.dropLast.getLast? = some next then rewind rows.dropLast rest else none

theorem branchStep (x : Branch) (a : Nat) :
    branch x (a + 1) = branch x a ++ [block x a] := by
  simp [branch, List.range_succ]

theorem branchHead (x : Branch) (a : Nat) :
    (branch x (a + 1)).getLast? = some (block x a) := by
  rw [branchStep, List.getLast?_concat]

-- The exact order of published heads. At a fork the last publication is
-- the common ancestor, never its parent.
theorem revertOrder (x : Branch) (a f : Nat) :
    revertHeads x f a = ((List.range' f (a-f)).map (block x)).reverse := by
  induction a with
  | zero => simp [revertHeads]
  | succ a ih =>
    by_cases step : f < a + 1
    · have inc : a + 1 - f = a - f + 1 := by omega
      have join : List.range' f (a - f) ++ [a] = List.range' f (a - f + 1) := by
        have last := List.range'_append (s := f) (m := a-f) (n := 1) (step := 1)
        simpa [show f + (a - f) = a by omega, List.range'_succ] using last
      rw [revertHeads, if_pos (by simpa [revertMore] using step), ih, inc, ← join]
      simp
    · simp [revertHeads, revertMore, step, show a + 1 - f = 0 by omega]

theorem revertCount (x : Branch) (a f : Nat) : (revertHeads x f a).length = a - f := by
  simp [revertOrder]

-- At any successful write boundary the stored rows through that head are
-- exactly a prefix of the old branch. Failure of the next batch leaves it there.
theorem revertPrefix (x : Branch) (a f k : Nat) (done : k ≤ a - f) :
    rewind (branch x (a + 1)) ((revertHeads x f a).take k) =
      some (branch x (a - k + 1)) ∧
    (branch x (a - k + 1)).getLast? = some (block x (a - k)) := by
  refine ⟨?_, branchHead _ _⟩
  induction k generalizing a with
  | zero => simp [rewind]
  | succ k ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [revertHeads, if_pos (by simp [revertMore]; omega), List.take_succ_cons,
        rewind, branchStep x (a+1), List.dropLast_concat, branchHead, if_pos rfl,
        Nat.succ_sub_succ_eq_sub]
      exact ih a (by omega)

theorem atFork (x : Branch) (a f : Nat) (before : f ≤ a) :
    rewind (branch x (a + 1)) (revertHeads x f a) = some (branch x (f + 1)) := by
  have p := (revertPrefix x a f (a-f) (Nat.le_refl _)).1
  rw [List.take_of_length_le (by simp [revertCount]), show a - (a - f) = f by omega] at p
  exact p

theorem commonRows {x y : Branch} {parent : Block → Nat} {a b f : Nat}
    (left : Linked parent x a) (right : Linked parent y b) (shared : Shared x y a b f) :
    branch x (f + 1) = branch y (f + 1) := by
  apply List.map_congr_left
  intro i hi
  have hi' : i < f + 1 := List.mem_range.mp hi
  simp [block, sameBelow left right shared i (by omega)]

end Ghost.History

#print axioms Ghost.History.branchStep
#print axioms Ghost.History.branchHead
#print axioms Ghost.History.revertOrder
#print axioms Ghost.History.revertCount
#print axioms Ghost.History.revertPrefix
#print axioms Ghost.History.atFork
#print axioms Ghost.History.commonRows
