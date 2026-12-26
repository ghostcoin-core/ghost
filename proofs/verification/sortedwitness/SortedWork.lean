import SortedOutput

namespace Ghost.SortedWitness

-- Count hash cells in the dense levels. Slice headers, the original
-- records, and output buffers are outside this sum.
def cells (n : Nat) : Nat → Nat
  | 0 => n
  | d+1 => n + cells (nextWidth n) d

theorem rowsStored (r : Rules) (xs : List Leaf) (l d : Nat) :
    ((List.range' l (d+1)).map (fun j => (table r xs j).length)).sum =
    cells (table r xs l).length d := by
  induction d generalizing l with
  | zero => simp [cells]
  | succ d ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih, table, outputWidth, cells]

theorem totalCells (r : Rules) (xs : List Leaf) :
    ((List.range (height+1)).map (fun j => (table r xs j).length)).sum =
    cells xs.length height := by
  rw [List.range_eq_range', rowsStored, table, lengthBase]

theorem cellBound (n d : Nat) : cells n d ≤ 2*n + d := by
  induction d generalizing n with
  | zero => rw [cells]; omega
  | succ d ih =>
    rw [cells]
    have h := ih (nextWidth n)
    unfold nextWidth at *
    omega

theorem lastLevelOnly (r : Rules) (xs : List Leaf) (nonempty : 0 < xs.length)
    (bounded : xs.length ≤ 2^40) :
    ((List.range height).map (fun j => (table r xs j).length)).sum + 1 =
    cells xs.length height := by
  have h := totalCells r xs
  simpa [List.range_succ, oneRoot r xs nonempty bounded] using h

-- For a successful dense walk the original algorithm looks up each
-- child during construction, probes the parent table once per visited
-- node, then looks up the root and one sibling per record and level.
def probes (n : Nat) :=
  (cells n height - 1) + 2*(cells n height - n) + 1 + height*n

theorem derivedProbes (r : Rules) (xs : List Leaf) (nonempty : 0 < xs.length)
    (bounded : xs.length ≤ 2^40) :
    ((List.range height).map (fun j => (table r xs j).length)).sum +
    2 * ((List.range' 1 height).map (fun j => (table r xs j).length)).sum +
    1 + height * xs.length = probes xs.length := by
  have top := lastLevelOnly r xs nonempty bounded
  have rest := totalCells r xs
  rw [List.range_eq_range',List.range'_succ,List.map_cons,List.sum_cons,table,lengthBase] at rest
  rw [Nat.zero_add] at rest
  unfold probes
  omega

-- Indexing a compact row uses Go int for the widths and intermediate
-- double. The source bound leaves room for the rounding addition.
theorem machineBounds (r : Rules) (xs : List Leaf) (nonempty : 0 < xs.length)
    (bounded : xs.length ≤ 2^40) (l i : Nat)
    (valid : i < nextWidth (table r xs l).length) :
    (table r xs l).length + 1 < 2^63 ∧ left i < 2^63 ∧ right i < 2^63 := by
  have h := (widthRule _ _).mp valid
  have lower := Nat.shiftRight_le (xs.length - 1) l
  rw [exactWidth r xs nonempty] at h ⊢
  unfold left right
  omega

theorem pageCounts : cells 4096 height = 8219 ∧ probes 4096 = 180305 := by decide

theorem upperCounts : cells 65536 height = 131095 ∧ probes 65536 = 2883653 := by decide

#print axioms rowsStored
#print axioms totalCells
#print axioms cellBound
#print axioms lastLevelOnly
#print axioms derivedProbes
#print axioms machineBounds
#print axioms pageCounts
#print axioms upperCounts

end Ghost.SortedWitness
