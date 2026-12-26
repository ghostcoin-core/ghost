import ExtractedPlan

namespace Ghost.RestorePlan

/-- Ties retain the first minimum and the last maximum. -/
def winner (minimum : Bool) (rank : α → Nat) (x y : α) : α :=
  if minimum then (if rank x ≤ rank y then x else y)
  else (if rank y < rank x then x else y)

def choose (minimum : Bool) (rank : α → Nat) : List α → Option α
  | [] => none
  | x::xs => some (match choose minimum rank xs with
    | none => x
    | some y => winner minimum rank x y)

theorem winnerAssoc (minimum : Bool) (rank : α → Nat) (x y z : α) :
    winner minimum rank (winner minimum rank x y) z =
      winner minimum rank x (winner minimum rank y z) := by
  cases minimum <;> simp [winner] <;> grind

theorem leftFold (minimum : Bool) (rank : α → Nat) (x : α) (xs : List α) :
    choose minimum rank (x::xs) = some (xs.foldl (winner minimum rank) x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons,← ih]
    rw [choose]
    cases h : choose minimum rank ys <;> simp [choose,h,winnerAssoc]

theorem chooseNone (mode : Bool) (rank : α → Nat) (xs : List α) :
    choose mode rank xs = none ↔ xs = [] := by
  cases xs <;> simp [choose]

theorem chooseBest {mode : Bool} {rank : α → Nat} {xs : List α} {x : α}
    (picked : choose mode rank xs = some x) :
    x ∈ xs ∧ ∀ y ∈ xs, if mode then rank x ≤ rank y else rank y ≤ rank x := by
  induction xs generalizing x with
  | nil => simp [choose] at picked
  | cons a tail ih =>
    rw [choose] at picked
    cases h : choose mode rank tail with
    | none =>
      have nil := (chooseNone _ _ _).mp h
      subst tail
      simp [choose] at picked
      subst x
      simp
    | some b =>
      have ⟨mem,optimal⟩ := ih h
      simp [h] at picked
      subst x
      cases mode <;> simp [winner] at * <;> grind

def select (a : Answer) (key : Nat) (skipped : Skips) : Option Hint :=
  match a with
  | .hints xs => choose true Hint.position (xs.filter (tagEligible key skipped))
  | _ => none

def predecessor (a : Answer) (key : Nat) : Option Hint :=
  match a with
  | .hints xs => choose false Hint.tag (xs.filter (tagLow key))
  | _ => none

def markerChoice (a : Answer) (key : Nat) : Option Mark :=
  match a with
  | .markers xs => match xs.find? (markerExact key) with
    | some m => some m
    | none => choose false Mark.marker (xs.filter (markerLow key))
  | _ => none

theorem selectLowest {a : Answer} {key : Nat} {skipped : Skips} {x : Hint}
    (picked : select a key skipped = some x) :
    x.tag = key ∧ (key,x.position) ∉ skipped ∧
    ∃ xs, a = .hints xs ∧ x ∈ xs ∧
      ∀ y ∈ xs, y.tag = key → (key,y.position) ∉ skipped → x.position ≤ y.position := by
  cases a <;> simp [select] at picked
  rename_i xs
  have ⟨mem,best⟩ := chooseBest picked
  simp [tagEligible] at mem best
  exact ⟨mem.2.1,mem.2.2,xs,rfl,mem.1,best⟩

theorem selectMiss (xs : List Hint) (key : Nat) (skipped : Skips) :
    select (.hints xs) key skipped = none ↔
    ∀ h ∈ xs, h.tag = key → (key,h.position) ∈ skipped := by
  simp [select,chooseNone,List.filter_eq_nil_iff,tagEligible]

theorem predecessorBest {xs : List Hint} {key : Nat} {x : Hint}
    (picked : predecessor (.hints xs) key = some x) :
    x ∈ xs ∧ x.tag < key ∧ ∀ y ∈ xs, y.tag < key → y.tag ≤ x.tag := by
  unfold predecessor at picked
  have ⟨mem,best⟩ := chooseBest picked
  simp [tagLow] at mem best
  exact ⟨mem.1,mem.2,best⟩

theorem markerHit {xs : List Mark} {key : Nat} {x : Mark}
    (first : xs.find? (markerExact key) = some x) :
    markerChoice (.markers xs) key = some x ∧ x ∈ xs ∧ x.marker = key := by
  have h := List.find?_some first
  exact ⟨by simp [markerChoice,first], List.mem_of_find?_eq_some first, by simpa [markerExact] using h⟩

theorem markerBefore {xs : List Mark} {key : Nat} {x : Mark}
    (miss : xs.find? (markerExact key) = none)
    (picked : markerChoice (.markers xs) key = some x) :
    x ∈ xs ∧ x.marker < key ∧ ∀ y ∈ xs, y.marker < key → y.marker ≤ x.marker := by
  simp only [markerChoice,miss] at picked
  have ⟨mem,best⟩ := chooseBest picked
  simp [markerLow] at mem best
  exact ⟨mem.1,mem.2,best⟩

#print axioms winnerAssoc
#print axioms leftFold
#print axioms chooseNone
#print axioms chooseBest
#print axioms selectLowest
#print axioms selectMiss
#print axioms predecessorBest
#print axioms markerHit
#print axioms markerBefore

end Ghost.RestorePlan
