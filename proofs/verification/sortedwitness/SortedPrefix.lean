import SortedLayout

namespace Ghost.SortedWitness

-- A leaf is an already-checked link record in increasing key order.
-- Digest, field encoding and key are arbitrary shared values.
structure Leaf where
  pos : Nat
  digest : Nat
  key : Nat
  payload : List Nat

def positions (xs : List Leaf) := xs.map Leaf.pos
def dense (xs : List Leaf) := (positions xs).all fun p => !outside p xs.length

-- The seen-position check occurs before appending to either input list.
def uniqueWalk (seen : List Nat) : List Nat → Bool
  | [] => true
  | p::ps => if p ∈ seen then false else uniqueWalk (p::seen) ps

theorem walkRule (xs seen : List Nat) :
    uniqueWalk seen xs = true ↔ xs.Nodup ∧ ∀ i ∈ xs, i ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [uniqueWalk]
  | cons p ps ih =>
    simp only [uniqueWalk, List.nodup_cons, List.forall_mem_cons]
    by_cases used : p ∈ seen
    · simp [used]
    · simp only [used, if_false, ih, List.mem_cons, not_or]
      constructor
      · rintro ⟨clean, fresh⟩
        exact ⟨⟨fun h => (fresh p h).1 rfl,clean⟩,id,fun i h => (fresh i h).2⟩
      · rintro ⟨⟨away,clean⟩,_,fresh⟩
        exact ⟨clean,fun i h => ⟨fun eq => away (eq ▸ h),fresh i h⟩⟩

theorem distinct {xs : List Leaf} (valid : uniqueWalk [] (positions xs) = true) :
    (positions xs).Nodup := ((walkRule _ _).mp valid).1

theorem denseRule (xs : List Leaf) :
    dense xs = true ↔ ∀ p ∈ positions xs, p < xs.length := by
  simp [dense, List.all_eq_true, outside]

theorem rejectGap (xs : List Leaf) :
    dense xs = false ↔ ∃ p ∈ positions xs, xs.length ≤ p := by
  simp [← Bool.not_eq_true, denseRule]

-- Removing the head from its enclosing list leaves room for the
-- remaining distinct members, in any order.
theorem room {xs ys : List Nat} (clean : xs.Nodup) (included : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨away, rest⟩ := List.nodup_cons.mp clean
    obtain ⟨prefixes,suffixes,rfl⟩ := List.append_of_mem (included List.mem_cons_self)
    have inside : xs ⊆ prefixes ++ suffixes := by
      intro a h
      have prior := included (List.mem_cons_of_mem _ h)
      rcases List.mem_append.mp prior with before | after
      · exact List.mem_append_left _ before
      · rcases List.mem_cons.mp after with rfl | tail
        · exact False.elim (away h)
        · exact List.mem_append_right _ tail
    have small := ih rest inside
    simp only [List.length_cons, List.length_append] at small ⊢
    omega

theorem covers {xs : List Leaf} (valid : uniqueWalk [] (positions xs) = true)
    (choose : dense xs = true) (p : Nat) :
    p ∈ positions xs ↔ p < xs.length := by
  have all := (denseRule xs).mp choose
  refine ⟨all p, ?_⟩
  intro short
  by_cases mem : p ∈ positions xs
  · exact mem
  have uniq := List.nodup_cons.mpr ⟨mem,distinct valid⟩
  have subset : p :: positions xs ⊆ List.range xs.length := by
    intro j h
    rw [List.mem_range]
    rcases List.mem_cons.mp h with rfl | prior
    · exact short
    · exact all _ prior
  have tooMany := room uniq subset
  simp [positions] at tooMany
  omega

theorem markerSelection {xs : List Leaf} {count : Nat} (length : xs.length = count)
    (bounded : ∀ p ∈ positions xs, p < count) : dense xs = true :=
  (denseRule xs).mpr (length.symm ▸ bounded)

#print axioms walkRule
#print axioms distinct
#print axioms denseRule
#print axioms rejectGap
#print axioms room
#print axioms covers
#print axioms markerSelection

end Ghost.SortedWitness
