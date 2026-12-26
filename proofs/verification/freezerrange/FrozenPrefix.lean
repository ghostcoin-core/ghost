import FrozenRequest

namespace Ghost.FrozenRange

variable {α : Type}

/-- The physical loop checks the next length before appending it. If the
first item alone exceeds the limit it ends the loop immediately. -/
def diskPlan (size : α → Nat) (budget index used : Nat) : List α → List α
  | [] => []
  | x :: xs =>
    if diskStop index budget used (size x) then []
    else if diskFull budget (used + size x) then [x]
    else x :: diskPlan size budget (index + 1) (used + size x) xs

/-- The second pass tests the declared decoded size before decoding. -/
def decodedPlan (size : α → Nat) (budget index used : Nat) : List α → List α
  | [] => []
  | x :: xs =>
    if decodedStop index budget used (size x) then []
    else x :: decodedPlan size budget (index + 1) (used + size x) xs

theorem no_room (size : α → Nat) (budget index used : Nat) (xs : List α)
    (h : diskFull budget used = true) :
    decodedPlan size budget (index + 1) used xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have stop : decodedStop (index+1) budget used (size x) = true := by
      simp [diskFull, decodedStop] at h ⊢
      omega
    simp [decodedPlan, stop]

theorem same_cut (size : α → Nat) (budget index used : Nat) (xs : List α) :
    diskPlan size budget index used xs = decodedPlan size budget index used xs := by
  induction xs generalizing index used with
  | nil => rfl
  | cons x xs ih =>
    rw [diskPlan, decodedPlan]
    have gates : diskStop index budget used (size x) =
        decodedStop index budget used (size x) := rfl
    rw [gates]
    by_cases full : diskFull budget (used + size x) = true
    · rw [if_pos full, no_room size budget index _ xs full]
    · rw [if_neg full, ih]

/-- Reference contract with both limits checked on each record. -/
def fitting (disk plain : α → Nat) (budget index a b : Nat) : List α → List α
  | [] => []
  | x :: xs =>
    if index > 0 ∧ budget ≠ 0 ∧ (a + disk x > budget ∨ b + plain x > budget) then []
    else x :: fitting disk plain budget (index + 1) (a + disk x) (b + plain x) xs

theorem both_limits (disk plain : α → Nat) (budget index a b : Nat) (xs : List α) :
    decodedPlan plain budget index b (diskPlan disk budget index a xs) =
      fitting disk plain budget index a b xs := by
  rw [same_cut]
  induction xs generalizing index a b with
  | nil => rfl
  | cons x xs ih =>
    rw [decodedPlan, fitting]
    by_cases h : decodedStop index budget a (disk x) = true
    · have too : index > 0 ∧ budget ≠ 0 ∧ (a + disk x > budget ∨ b + plain x > budget) := by
        simp [decodedStop] at h
        omega
      simp [h, too, decodedPlan]
    · rw [if_neg h, decodedPlan]
      by_cases k : decodedStop index budget b (plain x) = true
      · have too : index > 0 ∧ budget ≠ 0 ∧ (a + disk x > budget ∨ b + plain x > budget) := by
          simp [decodedStop] at k
          omega
        simp [k, too]
      · have fits : ¬(index > 0 ∧ budget ≠ 0 ∧ (a + disk x > budget ∨ b + plain x > budget)) := by
          simp [decodedStop] at h k
          omega
        rw [if_neg k, if_neg fits, ih]

theorem first_kept (disk plain : α → Nat) (budget : Nat) (x : α) (xs : List α) :
    (decodedPlan plain budget 0 0 (diskPlan disk budget 0 0 (x :: xs))).head? = some x := by
  rw [both_limits]
  simp [fitting]

theorem no_limit (disk plain : α → Nat) (index a b : Nat) (xs : List α) :
    decodedPlan plain 0 index b (diskPlan disk 0 index a xs) = xs := by
  rw [both_limits]
  induction xs generalizing index a b with
  | nil => rfl
  | cons x xs ih => simp [fitting, ih]

def total (size : α → Nat) (xs : List α) : Nat := (xs.map size).sum

theorem fit_prefix (disk plain : α → Nat) (budget index a b : Nat) (xs : List α) :
    let got := fitting disk plain budget index a b xs
    ∃ rest, xs = got ++ rest ∧
      (∀ y ys, rest = y :: ys →
        0 < index + got.length ∧ budget ≠ 0 ∧
        (a + total disk got + disk y > budget ∨ b + total plain got + plain y > budget)) := by
  induction xs generalizing index a b with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x xs ih =>
    dsimp only
    rw [fitting]
    split
    · refine ⟨x :: xs, rfl, ?_⟩
      intro y ys eq
      cases eq
      simp only [List.length_nil, Nat.add_zero, total, List.map_nil, List.sum_nil]
      assumption
    · obtain ⟨rest,splitRows,next⟩ := ih (index+1) (a+disk x) (b+plain x)
      refine ⟨rest, by rw [List.cons_append, ← splitRows], ?_⟩
      intro y ys hr
      specialize next y ys hr
      simp only [List.length_cons, total, List.map_cons, List.sum_cons] at next ⊢
      omega

theorem fit_budget (disk plain : α → Nat) (budget index a b : Nat) (xs : List α)
    (limited : budget ≠ 0) :
    let got := fitting disk plain budget index a b xs
    got = [] ∨ (index = 0 ∧ got.length = 1) ∨
      (a + total disk got ≤ budget ∧ b + total plain got ≤ budget) := by
  induction xs generalizing index a b with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    dsimp only
    rw [fitting]
    split
    · exact Or.inl rfl
    · specialize ih (index + 1) (a + disk x) (b + plain x)
      rcases ih with empty | one | bound
      · rw [empty]
        simp [total]
        omega
      · omega
      · right
        right
        simp only [total, List.map_cons, List.sum_cons] at bound ⊢
        omega

end Ghost.FrozenRange
