import SortedPrefix

namespace Ghost.SortedWitness

-- Presence and the stored hash are separate. A zero digest at an
-- occupied index must never be interpreted as an absent node.
abbrev Row := Nat → Option Nat

def view (xs : List Nat) : Row := fun i => xs[i]?
def write (m : Row) (e : Leaf) : Row := fun i => if e.pos = i then some e.digest else m i
def put (xs : List Nat) (e : Leaf) := xs.set e.pos e.digest

def compact (xs : List Leaf) := xs.foldl put (List.replicate xs.length 0)
def original (xs : List Leaf) := xs.foldl write (fun _ => none)

theorem lengthPut (xs : List Leaf) (a : List Nat) :
    (xs.foldl put a).length = a.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons e xs ih => simp [ih,put]

theorem lengthBase (xs : List Leaf) : (compact xs).length = xs.length := by
  simp [compact, lengthPut]

theorem domain (xs : List Leaf) (m : Row) (i : Nat) :
    xs.foldl write m i = none ↔ i ∉ positions xs ∧ m i = none := by
  induction xs generalizing m with
  | nil => simp [positions]
  | cons e xs ih =>
    by_cases same : e.pos = i
    · simp [positions, ih, write, same]
    · simp [positions, ih, write, same, Ne.symm same]

theorem stagedBase (xs : List Leaf) (a : List Nat) (m : Row)
    (bounds : ∀ p ∈ positions xs, p < a.length)
    (aligned : ∀ i, m i ≠ none → view a i = m i) (i : Nat) :
    xs.foldl write m i ≠ none → view (xs.foldl put a) i = xs.foldl write m i := by
  induction xs generalizing a m with
  | nil => exact aligned i
  | cons e xs ih =>
    apply ih (put a e) (write m e)
    · intro p mem
      simp only [put, List.length_set]
      exact bounds p (List.mem_cons_of_mem _ mem)
    · intro p present
      have here := bounds e.pos List.mem_cons_self
      by_cases same : e.pos = p
      · subst p
        simp [view, put, write, here]
      · simp [view, put, write, same]
        exact aligned p (by simpa [write, same] using present)

theorem baseAgreement {xs : List Leaf} (valid : uniqueWalk [] (positions xs) = true)
    (choose : dense xs = true) : view (compact xs) = original xs := by
  funext i
  by_cases inside : i < xs.length
  · have occupied : original xs i ≠ none := by
      rw [original, Ne, domain]
      exact fun h => h.1 ((covers valid choose _).mpr inside)
    apply stagedBase xs _ _ _ _ i occupied
    · simpa only [List.length_replicate] using (denseRule xs).mp choose
    · simp
  · have empty : original xs i = none :=
      (domain _ _ _).mpr ⟨fun mem => inside ((covers valid choose _).mp mem),rfl⟩
    rw [empty, view]
    apply List.getElem?_eq_none
    simpa [lengthBase] using Nat.le_of_not_lt inside

#print axioms lengthPut
#print axioms lengthBase
#print axioms domain
#print axioms stagedBase
#print axioms baseAgreement

end Ghost.SortedWitness
