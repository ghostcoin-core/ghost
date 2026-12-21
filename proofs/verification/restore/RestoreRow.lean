import RestoreCarry

namespace Ghost.PIR

def empty : Pair := ⟨0,0⟩
def row (xs : List (Nat × Nat)) := xs.foldl accumulate empty

def Safe : Pair → List (Nat × Nat) → Prop
  | u, [] => fits u
  | u, v::vs =>
    let prod := mul64 v.1 v.2
    fits u ∧ fits prod ∧ (add64 u.low prod.low).high ≤ 1 ∧
    prod.high + (add64 u.low prod.low).high < base ∧ nextHigh u prod < base ∧
    Safe (increment u prod) vs

variable {u : Pair} {xs : List (Nat × Nat)}

theorem eachStep (start : fits u) (ok : ∀ x ∈ xs, valid x)
    (room : join u + partialSum xs < storage) :
    Safe u xs ∧ join (xs.foldl accumulate u) = join u + partialSum xs := by
  induction xs generalizing u with
  | nil => simp [Safe,start,partialSum]
  | cons v vs ih =>
    have one : cells v.1 v.2 := ok v (by simp)
    have pair := fullProduct (Nat.lt_trans one.1 qFits) (Nat.lt_trans one.2 qFits)
    have rest : ∀ x ∈ vs, valid x := fun x h => ok x (List.mem_cons_of_mem _ h)
    change join u + (v.1*v.2 + partialSum vs) < storage at room
    have bound : join u + join (mul64 v.1 v.2) < storage := by rw [pair.2]; omega
    have carry := highFits start pair.1 bound
    have sum := addPair start pair.1 bound
    have n := ih sum.1 rest (by rw [sum.2,pair.2]; omega)
    refine ⟨⟨start,pair.1,(fullSum start.2 pair.1.2).2.2,carry.2,carry.1,n.1⟩,?_⟩
    change join (vs.foldl accumulate (increment u (mul64 v.1 v.2))) =
      join u + (v.1*v.2 + partialSum vs)
    rw [n.2,sum.2,pair.2,Nat.add_assoc]

theorem finalFits (safe : Safe u xs) : fits (xs.foldl accumulate u) := by
  induction xs generalizing u with
  | nil => exact safe
  | cons v vs ih =>
    rw [List.foldl_cons]
    exact ih safe.2.2.2.2.2

theorem rowExact (ok : ∀ x ∈ xs, valid x) (count : xs.length ≤ maxCols) :
    Safe empty xs ∧ join (row xs) = partialSum xs := by
  have start : fits empty := ⟨positive,positive⟩
  have cap := rowBound xs ok count
  have zero : join empty = 0 := rfl
  have result := eachStep start ok (by rw [zero,Nat.zero_add]; exact cap)
  rw [zero,Nat.zero_add] at result
  exact result

theorem rowProduct (ok : ∀ x ∈ xs, valid x) (count : xs.length ≤ maxCols) :
    Safe empty xs ∧ reduce128 (row xs) = partialSum xs % q ∧ reduce128 (row xs) < q := by
  have eq := rowExact ok count
  have f : fits (row xs) := finalFits eq.1
  exact ⟨eq.1,(reduction f).1.trans (congrArg (· % q) eq.2),(reduction f).2⟩

theorem reset : row [] = empty ∧ reduce128 (row []) = 0 := by decide

theorem concatenation {a b : List (Nat × Nat)} (ok : ∀ x ∈ a ++ b, valid x)
    (count : (a++b).length ≤ maxCols) :
    reduce128 (row (a ++ b)) = (partialSum a + partialSum b)%q := by
  rw [(rowProduct ok count).2.1]
  simp [partialSum]

end Ghost.PIR

#print axioms Ghost.PIR.eachStep
#print axioms Ghost.PIR.finalFits
#print axioms Ghost.PIR.rowExact
#print axioms Ghost.PIR.rowProduct
#print axioms Ghost.PIR.reset
#print axioms Ghost.PIR.concatenation
