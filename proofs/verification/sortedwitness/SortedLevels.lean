import SortedSparse

namespace Ghost.SortedWitness

theorem widthRule (p n : Nat) : p < nextWidth n ↔ 2*p < n := by
  unfold nextWidth
  omega

theorem leftSafe {p n : Nat} (h : p < nextWidth n) : left p < n :=
  (widthRule p n).mp h

theorem finalPair {p n : Nat} (h : p < nextWidth n) (miss : n ≤ right p) :
    p+1 = nextWidth n ∧ right p = n ∧ n % 2 = 1 := by
  unfold right nextWidth at *
  omega

def get (r : Rules) (level : Nat) (xs : List Nat) (i : Nat) :=
  if inRow i xs.length then xs[i]?.getD 0 else r.fallback level i

def build (r : Rules) (level : Nat) (xs : List Nat) :=
  List.ofFn fun i : Fin (nextWidth xs.length) =>
    r.combine level (xs.get ⟨left i.val,leftSafe i.isLt⟩) (get r level xs (right i.val))

theorem sameRead (r : Rules) (level : Nat) (xs : List Nat) (i : Nat) :
    get r level xs i = read r level (view xs) i := by
  by_cases h : i < xs.length
  · simp [get,inRow,read,view,h]
  · simp [get,inRow,read,view,h]

theorem outputWidth (r : Rules) (level : Nat) (xs : List Nat) :
    (build r level xs).length = nextWidth xs.length := by simp [build]

theorem extent (xs : List Nat) (i : Nat) : view xs i ≠ none ↔ i < xs.length := by
  simp [view]

theorem parentRange (xs : List Nat) (p : Nat) :
    hasChild (view xs) p ↔ p < nextWidth xs.length := by
  rw [hasChild, extent, extent, (oldChildren p).1, (oldChildren p).2, widthRule]
  omega

theorem parentValue (r : Rules) (level : Nat) (xs : List Nat) (p : Nat)
    (within : p < nextWidth xs.length) :
    hashParent r level (view xs) p =
      r.combine level (xs.get ⟨left p,leftSafe within⟩) (get r level xs (right p)) := by
  have a : first p = left p := (oldChildren p).1
  have b : second p = right p := (oldChildren p).2
  rw [hashParent,a,b,sameRead]
  simp only [read,view,List.getElem?_eq_getElem (leftSafe within), Option.getD_some]
  rfl

theorem oneLevel (r : Rules) (level : Nat) (xs : List Nat) :
    view (build r level xs) = sparse r level (view xs) := by
  funext i
  rw [view, build, List.getElem?_ofFn, sparse]
  by_cases h : i < nextWidth xs.length
  · rw [dif_pos h, if_pos ((parentRange xs i).mpr h), parentValue r level xs i h]
  · rw [dif_neg h, if_neg (mt (parentRange xs i).mp h)]

def table (r : Rules) (xs : List Leaf) : Nat → List Nat
  | 0 => compact xs
  | n+1 => build r n (table r xs n)

def maps (r : Rules) (xs : List Leaf) : Nat → Row
  | 0 => original xs
  | n+1 => sparse r n (maps r xs n)

-- A different Go map traversal can be used on each level.
def iterated (r : Rules) (xs : List Leaf) (keys : Nat → List Nat) : Nat → Row
  | 0 => original xs
  | n+1 => (keys n).foldl (visit (hashParent r n (iterated r xs keys n))) (fun _ => none)

theorem anyOrder (r : Rules) (xs : List Leaf) (keys : Nat → List Nat)
    (complete : ∀ l < height, ∀ i, i ∈ keys l ↔ iterated r xs keys l i ≠ none)
    (n : Nat) (h : n ≤ height) : iterated r xs keys n = maps r xs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterated, iteration r n _ _ (complete n h), ih (by omega), maps]

theorem allLevels (r : Rules) {xs : List Leaf} (valid : uniqueWalk [] (positions xs) = true)
    (choose : dense xs = true) (n : Nat) : view (table r xs n) = maps r xs n := by
  induction n with
  | zero => exact baseAgreement valid choose
  | succ n ih => rw [table,maps,oneLevel,ih]

theorem exactWidth (r : Rules) (xs : List Leaf) (nonempty : 0 < xs.length) (n : Nat) :
    (table r xs n).length = ((xs.length - 1) >>> n) + 1 := by
  induction n with
  | zero =>
    rw [table,lengthBase,Nat.shiftRight_zero]
    omega
  | succ n ih =>
    rw [table,outputWidth,ih,Nat.shiftRight_succ,nextWidth]
    omega

theorem oneRoot (r : Rules) (xs : List Leaf) (nonempty : 0 < xs.length)
    (capacity : xs.length ≤ 2^40) : (table r xs height).length = 1 := by
  rw [exactWidth r xs nonempty,Nat.shiftRight_eq_div_pow,height]
  omega

#print axioms widthRule
#print axioms leftSafe
#print axioms finalPair
#print axioms sameRead
#print axioms outputWidth
#print axioms extent
#print axioms parentRange
#print axioms parentValue
#print axioms oneLevel
#print axioms anyOrder
#print axioms allLevels
#print axioms exactWidth
#print axioms oneRoot

end Ghost.SortedWitness
