import RestoreRow

namespace Ghost.PIR

def gridIndex (cols i j k : Nat) := (i*cols+j)*n+k

def region (cols rows : Nat) := 0 < cols ∧ cols ≤ maxCols ∧ 0 < rows ∧ rows ≤ maxRows

variable {cols rows i j k : Nat}

theorem wholeSize (grid : region cols rows) : rows*cols*n ≤ 2^39 :=
  Nat.le_trans (Nat.mul_le_mul_right n (Nat.mul_le_mul grid.2.2.2 grid.2.1)) (by decide)

theorem sliceFits (grid : region cols rows) (r : i < rows) (c : j < cols) :
    (i*cols+j)*n < (i*cols+j+1)*n ∧
    (i*cols+j+1)*n ≤ rows*cols*n ∧ (i*cols+j+1)*n*8 ≤ 2^42 := by
  have next := Nat.mul_le_mul_right cols (show i+1 ≤ rows from r)
  rw [Nat.succ_mul] at next
  have cells : i*cols+j+1 ≤ rows*cols := by omega
  have edge := Nat.mul_le_mul_right n cells
  have limit := wholeSize grid
  have positive : 0 < n := by decide
  exact ⟨Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) positive,edge,by omega⟩

theorem gridBound (grid : region cols rows) (r : i < rows) (c : j < cols) (atK : k < n) :
    gridIndex cols i j k < rows*cols*n ∧ gridIndex cols i j k < 2^63 := by
  have room := (sliceFits grid r c).2.1
  rw [Nat.succ_mul] at room
  have limit := wholeSize grid
  unfold gridIndex
  omega

theorem location (cols i j : Nat) (c : j < cols) (atK : k < n) :
    let pos := gridIndex cols i j k
    pos / n / cols = i ∧ pos / n % cols = j ∧ pos % n = k := by
  have w : 0 < n := by decide
  have col : 0 < cols := by omega
  dsimp only [gridIndex]
  have atCell : ((i*cols+j)*n+k)/n = i*cols+j := by
    rw [Nat.mul_comm (i*cols+j),Nat.mul_add_div w,Nat.div_eq_of_lt atK,Nat.add_zero]
  rw [atCell,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt c,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt atK,Nat.mul_comm i,Nat.mul_add_div col,Nat.div_eq_of_lt c,Nat.add_zero]
  exact ⟨rfl,rfl,rfl⟩

theorem distinctCells {u v z : Nat} (a : j < cols) (b : v < cols) (f : k < n) (g : z < n)
    (same : gridIndex cols i j k = gridIndex cols u v z) : i = u ∧ j = v ∧ k = z := by
  have left := location cols i j a f
  have right := location cols u v b g
  dsimp only at left right
  rw [same] at left
  omega

def termAt (db : Nat → Nat) (v : Nat → Nat → Nat) (cols i k j : Nat) :=
  (db (gridIndex cols i j k),v j k)

def inputs (db : Nat → Nat) (v : Nat → Nat → Nat) (cols i k : Nat) :=
  (List.range cols).map (termAt db v cols i k)

theorem oneCoordinate {db : Nat → Nat} {v : Nat → Nat → Nat} (grid : region cols rows)
    (r : i < rows) (atK : k < n) (values : ∀ x < rows*cols*n, db x < q)
    (query : ∀ j < cols, ∀ k < n, v j k < q) :
    let input := inputs db v cols i k
    Safe empty input ∧ reduce128 (row input) = partialSum input % q ∧ reduce128 (row input) < q := by
  apply rowProduct
  · intro pair found
    obtain ⟨j,member,eq⟩ := List.mem_map.mp found
    have c := List.mem_range.mp member
    rw [← eq]
    exact ⟨values _ (gridBound grid r c atK).1,query _ c k atK⟩
  · simpa [inputs] using grid.2.1

end Ghost.PIR

#print axioms Ghost.PIR.wholeSize
#print axioms Ghost.PIR.sliceFits
#print axioms Ghost.PIR.gridBound
#print axioms Ghost.PIR.location
#print axioms Ghost.PIR.distinctCells
#print axioms Ghost.PIR.oneCoordinate
