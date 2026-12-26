import ChoiceRule

namespace Ghost.Choice

structure Head where
  work : Nat
  height : Nat
  hash : Nat
deriving DecidableEq, Repr

structure Challenge where
  next : Head
  retain : Option (Bool × Bool)
  draw : Bool
deriving DecidableEq, Repr

def compareHead (a : Head) (b : Challenge) : Race :=
  ⟨some a.work, some b.next.work, a.height, b.next.height, b.retain, b.draw⟩

def winner (a : Head) (b : Challenge) : Head :=
  if (nodeChoice (compareHead a b)).pick = some true then b.next else a

def select (a : Head) (xs : List Challenge) : Head := xs.foldl winner a

theorem selectedWork (a : Head) (b : Challenge) :
    (winner a b).work = max a.work b.next.work := by
  have ha : (compareHead a b).current = some a.work := rfl
  have hb : (compareHead a b).candidate = some b.next.work := rfl
  unfold winner
  split <;> rename_i h <;> rw [winIff _ ha hb, wins] at h <;> omega

theorem selectedHeight (a : Head) (b : Challenge) (same : a.work = b.next.work) :
    (winner a b).height = min a.height b.next.height := by
  have ha : (compareHead a b).current = some a.work := rfl
  have hb : (compareHead a b).candidate = some b.next.work := rfl
  unfold winner
  split <;> rename_i h <;> rw [winIff _ ha hb, wins] at h <;> simp only [compareHead] at h <;> omega

def dominates (a b : Head) : Prop :=
  a.work > b.work ∨ (a.work = b.work ∧ a.height ≤ b.height)

theorem transitive (a b c : Head) (ab : dominates a b) (bc : dominates b c) :
    dominates a c := by unfold dominates at *; omega

theorem both (a : Head) (b : Challenge) :
    dominates (winner a b) a ∧ dominates (winner a b) b.next := by
  have work := selectedWork a b
  have height := selectedHeight a b
  by_cases eq : a.work = b.next.work
  · specialize height eq
    unfold dominates
    omega
  · have selected : winner a b = a ∨ winner a b = b.next := by
      unfold winner
      split <;> simp
    rcases selected with h|h <;> rw [h] at work ⊢ <;> unfold dominates <;> omega

theorem retained (a : Head) (xs : List Challenge) :
    select a xs = a ∨ select a xs ∈ xs.map Challenge.next := by
  induction xs generalizing a with
  | nil => exact .inl rfl
  | cons x xs ih =>
    change select (winner a x) xs = _ ∨ select (winner a x) xs ∈ _
    rcases ih (winner a x) with eq | mem
    · rw [eq]
      unfold winner
      split <;> simp
    · exact .inr (List.mem_cons_of_mem _ mem)

theorem best (a : Head) (xs : List Challenge) :
    dominates (select a xs) a ∧ ∀ x ∈ xs, dominates (select a xs) x.next := by
  induction xs generalizing a with
  | nil => simp [select,dominates]
  | cons x xs ih =>
    obtain ⟨h,rest⟩ := ih (winner a x)
    have sides := both a x
    refine ⟨transitive _ _ _ h sides.1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | later
    · exact transitive _ _ _ h sides.2
    · exact rest y later

theorem sameScore (a : Head) (xs ys : List Challenge)
    (same : ∀ b, b ∈ xs.map Challenge.next ↔ b ∈ ys.map Challenge.next) :
    (select a xs).work = (select a ys).work ∧
    (select a xs).height = (select a ys).height := by
  have cover (us vs : List Challenge)
      (all : ∀ b, b ∈ us.map Challenge.next → b ∈ vs.map Challenge.next) :
      dominates (select a vs) (select a us) := by
    rcases retained a us with eq | mem
    · rw [eq]
      exact (best a vs).1
    · obtain ⟨b,hb,eq⟩ := List.mem_map.mp (all _ mem)
      rw [← eq]
      exact (best a vs).2 b hb
  have ab := cover xs ys (fun b => (same b).mp)
  have ba := cover ys xs (fun b => (same b).mpr)
  unfold dominates at *
  omega

end Ghost.Choice

#print axioms Ghost.Choice.selectedWork
#print axioms Ghost.Choice.selectedHeight
#print axioms Ghost.Choice.transitive
#print axioms Ghost.Choice.both
#print axioms Ghost.Choice.retained
#print axioms Ghost.Choice.best
#print axioms Ghost.Choice.sameScore
