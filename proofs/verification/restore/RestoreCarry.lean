import RestoreOperations

namespace Ghost.PIR

def nextHigh (u v : Pair) := u.high + (v.high + (add64 u.low v.low).high)

def increment (u v : Pair) : Pair :=
  let sum := add64 u.low v.low
  ⟨(u.high + (v.high + sum.high)%base)%base,sum.low⟩

variable {u v : Pair} {x a b : Nat}

theorem carrySum (f : fits u) (g : fits v) :
    nextHigh u v * base + (add64 u.low v.low).low = join u + join v := by
  have low := (fullSum f.2 g.2).2.1
  unfold join at *
  unfold nextHigh
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem highFits (f : fits u) (g : fits v) (bound : join u + join v < storage) :
    nextHigh u v < base ∧ v.high + (add64 u.low v.low).high < base := by
  have eq := carrySum f g
  have small : nextHigh u v < base := by
    apply Nat.lt_of_not_ge
    intro bad
    have lower := Nat.mul_le_mul_right base bad
    unfold storage at bound
    omega
  unfold nextHigh at *
  omega

theorem addPair (f : fits u) (g : fits v) (bound : join u + join v < storage) :
    fits (increment u v) ∧ join (increment u v) = join u + join v := by
  have h := highFits f g bound
  have eq : increment u v = ⟨nextHigh u v,(add64 u.low v.low).low⟩ := by
    dsimp only [increment]
    unfold nextHigh at h ⊢
    rw [Nat.mod_eq_of_lt h.2,Nat.mod_eq_of_lt h.1]
  rw [eq]
  exact ⟨⟨h.1,(fullSum f.2 g.2).1.2⟩,carrySum f g⟩

def cells (a b : Nat) := a < q ∧ b < q
def contribution (v : Nat × Nat) := v.1 * v.2
def valid (v : Nat × Nat) := cells v.1 v.2
def partialSum (xs : List (Nat × Nat)) := (xs.map contribution).sum
def accumulate (u : Pair) (v : Nat × Nat) := increment u (mul64 v.1 v.2)

def boundPerColumn := 2^100

theorem maxTerm (h : cells a b) : a*b < boundPerColumn := by
  have x := Nat.mul_lt_mul_of_lt_of_le h.1 (Nat.le_of_lt h.2) qPositive
  exact Nat.lt_trans x (by decide)

theorem columnBound (xs : List (Nat × Nat)) (ok : ∀ x ∈ xs, valid x) :
    partialSum xs ≤ xs.length * (boundPerColumn - 1) := by
  induction xs with
  | nil => simp [partialSum]
  | cons head tail ih =>
    have rest := ih (fun x h => ok x (List.mem_cons_of_mem _ h))
    have small := maxTerm (ok head (by simp))
    change head.1 * head.2 < boundPerColumn at small
    rw [List.length_cons,Nat.succ_mul]
    change head.1 * head.2 + partialSum tail ≤ _
    omega

theorem totalBound (xs : List (Nat × Nat)) (ok : ∀ x ∈ xs, valid x)
    (count : xs.length ≤ maxCols) : partialSum xs < 2^114 := by
  have bound := columnBound xs ok
  have hi := Nat.mul_le_mul_right (boundPerColumn - 1) count
  exact Nat.lt_of_le_of_lt (Nat.le_trans bound hi) (by decide)

theorem rowBound (xs : List (Nat × Nat)) (ok : ∀ x ∈ xs, valid x)
    (count : xs.length ≤ maxCols) : partialSum xs < storage :=
  Nat.lt_trans (totalBound xs ok count) (by decide)

end Ghost.PIR

#print axioms Ghost.PIR.carrySum
#print axioms Ghost.PIR.highFits
#print axioms Ghost.PIR.addPair
#print axioms Ghost.PIR.maxTerm
#print axioms Ghost.PIR.columnBound
#print axioms Ghost.PIR.totalBound
#print axioms Ghost.PIR.rowBound
