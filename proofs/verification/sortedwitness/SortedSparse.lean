import SortedBase

namespace Ghost.SortedWitness

structure Rules where
  fallback : Nat → Nat → Nat
  combine : Nat → Nat → Nat → Nat

def read (r : Rules) (level : Nat) (row : Row) (i : Nat) :=
  (row i).getD (r.fallback level i)

def hashParent (r : Rules) (level : Nat) (row : Row) (p : Nat) :=
  r.combine level (read r level row (first p)) (read r level row (second p))

def hasChild (row : Row) (p : Nat) := row (first p) ≠ none ∨ row (second p) ≠ none

instance (row : Row) (p : Nat) : Decidable (hasChild row p) := by
  unfold hasChild
  infer_instance

def sparse (r : Rules) (level : Nat) (row : Row) : Row :=
  fun p => if hasChild row p then some (hashParent r level row p) else none

-- Original map traversal. An earlier sibling may already have added
-- the parent. Other rows, including the input row, never change.
def visit (f : Nat → Nat) (up : Row) (i : Nat) : Row :=
  let p := parentOf i
  if (up p).isSome then up else fun j => if j = p then some (f p) else up j

theorem oldChildren (p : Nat) : first p = 2*p ∧ second p = 2*p+1 := by
  rw [first, second, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2^1)]
  simp [Nat.shiftLeft_eq, Nat.mul_comm]

theorem pairOf (i p : Nat) : parentOf i = p ↔ first p = i ∨ second p = i := by
  rw [parentOf, (oldChildren p).1, (oldChildren p).2, Nat.shiftRight_eq_div_pow]
  omega

theorem unchanged (f : Nat → Nat) (up : Row) (i p : Nat) (other : p ≠ parentOf i) :
    visit f up i p = up p := by
  unfold visit
  split
  · rfl
  · simp [other]

theorem firstUse (f : Nat → Nat) (up : Row) (i : Nat) :
    visit f up i (parentOf i) = (up (parentOf i)).or (some (f (parentOf i))) := by
  cases h : up (parentOf i) <;> simp [visit,h,Option.or]

theorem foldMap (f : Nat → Nat) (keys : List Nat) (up : Row) (p : Nat) :
    keys.foldl (visit f) up p = (up p).or
      (if p ∈ keys.map parentOf then some (f p) else none) := by
  induction keys generalizing up with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons, ih]
    by_cases eq : p = parentOf i
    · subst p
      rw [firstUse]
      cases up (parentOf i) <;> simp [Option.or]
    · rw [unchanged f up i p eq]
      simp [eq]

-- Any enumeration of occupied map keys works. Neither a deterministic
-- order nor a particular hash value is required.
theorem iteration (r : Rules) (level : Nat) (row : Row) (keys : List Nat)
    (exactly : ∀ i, i ∈ keys ↔ row i ≠ none) :
    keys.foldl (visit (hashParent r level row)) (fun _ => none) = sparse r level row := by
  funext p
  have pairs : p ∈ keys.map parentOf ↔ hasChild row p := by
    rw [List.mem_map]
    constructor
    · rintro ⟨i,hit,atParent⟩
      rcases (pairOf i p).mp atParent with rfl | rfl
      · exact .inl ((exactly _).mp hit)
      · exact .inr ((exactly _).mp hit)
    · rintro (a|b)
      · exact ⟨_,(exactly _).mpr a,(pairOf _ _).mpr (.inl rfl)⟩
      · exact ⟨_,(exactly _).mpr b,(pairOf _ _).mpr (.inr rfl)⟩
  simp [foldMap, sparse, pairs, Option.or]

#print axioms oldChildren
#print axioms pairOf
#print axioms unchanged
#print axioms firstUse
#print axioms foldMap
#print axioms iteration

end Ghost.SortedWitness
