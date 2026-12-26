import ReceiptOrder

namespace Ghost.ReceiptTrie

theorem Before.strict {xs ys} (h : Before xs ys) : xs < ys := by
  change List.Lex (· < ·) xs ys
  induction h with
  | head lt => exact .rel lt
  | next _ ih => exact .cons ih

private theorem oneOrder {xs ys : List Nat} (same : xs.Perm ys)
    (a : xs.Pairwise fun x y => Before (key x) (key y))
    (b : ys.Pairwise fun x y => key x ≤ key y) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using same
  | cons x xs ih =>
    cases ys with
    | nil => have e := same.length_eq; simp at e
    | cons y ys =>
      obtain ⟨lo, as⟩ := List.pairwise_cons.mp a
      obtain ⟨hi, bs⟩ := List.pairwise_cons.mp b
      by_cases eq : x = y
      · subst y
        exact congrArg (List.cons x) (ih same.cons_inv as bs)
      have left : x ∈ y :: ys := same.mem_iff.mp (by simp)
      have right : y ∈ x :: xs := same.mem_iff.mpr (by simp)
      exact False.elim ((hi x (by simpa [eq] using left))
        (lo y (by simpa [Ne.symm eq] using right)).strict)

-- Any materialized sort with these two contracts visits precisely the
-- same indices, hence values, as traversal by rank.
theorem sameAsSort {n : Nat} {materialized : List Nat} (size : n ≤ 2^64)
    (same : materialized.Perm (List.range n))
    (ordered : (materialized.map key).Pairwise (· ≤ ·)) : visits n = materialized :=
  oneOrder ((visitsAll n).trans same.symm) (List.pairwise_map.mp (sorted n size))
    (List.pairwise_map.mp ordered)

def keyLe (i j : Nat) := decide (key i ≤ key j)

def baseline (n : Nat) := (List.range n).mergeSort keyLe

theorem baselineSorted (n : Nat) :
    (baseline n).Perm (List.range n) ∧ ((baseline n).map key).Pairwise (· ≤ ·) := by
  refine ⟨List.mergeSort_perm _ _, List.pairwise_map.mpr ?_⟩
  have trans : ∀ i j k, keyLe i j = true → keyLe j k = true → keyLe i k = true := by
    intro i j k
    simp only [keyLe, decide_eq_true_eq]
    exact List.le_trans
  have total : ∀ i j, (keyLe i j || keyLe j i) = true := by
    intro i j
    simp only [keyLe, Bool.or_eq_true, decide_eq_true_eq]
    exact List.le_total _ _
  exact (List.sorted_mergeSort trans total (List.range n)).imp (by simp [keyLe])

theorem Before.strip {xs ys} (start : List Nat)
    (h : Before (start ++ xs) (start ++ ys)) : Before xs ys := by
  induction start with
  | nil => exact h
  | cons a rest ih =>
    cases h with
    | head lt => omega
    | next tail => exact ih tail

theorem Before.heads {a b xs ys} (h : Before (a :: xs) (b :: ys)) : a ≤ b := by
  cases h <;> omega

def shared : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => if x = y then x :: shared xs ys else []
  | _, _ => []

theorem firstDifference {xs ys} (h : Before xs ys) :
    ∃ a b us vs, a < b ∧ xs = shared xs ys ++ a :: us ∧ ys = shared xs ys ++ b :: vs := by
  induction h with
  | @head a b xs ys lt =>
    exact ⟨a, b, xs, ys, lt, by simp [shared, Nat.ne_of_lt lt], by simp [shared, Nat.ne_of_lt lt]⟩
  | @next x xs ys _ ih =>
    obtain ⟨a, b, us, vs, lt, hx, hy⟩ := ih
    refine ⟨a, b, us, vs, lt, ?_, ?_⟩
    · simp only [shared, if_true, List.cons_append]
      exact congrArg (List.cons x) hx
    · simp only [shared, if_true, List.cons_append]
      exact congrArg (List.cons x) hy

theorem between {xs ys middle} (start : List Nat)
    (lo : Before (start ++ xs) middle) (hi : Before middle (start ++ ys)) :
    ∃ rest, middle = start ++ rest := by
  induction start generalizing middle with
  | nil => exact ⟨middle, rfl⟩
  | cons a start ih =>
    cases middle with
    | nil => cases lo
    | cons b tail =>
      have e := Nat.le_antisymm lo.heads hi.heads
      subst b
      obtain ⟨rest, eq⟩ := ih (Before.strip [a] lo) (Before.strip [a] hi)
      exact ⟨rest, congrArg (List.cons a) eq⟩

def covers (start : List Nat) (paths : List (List Nat)) :=
  ∀ x ∈ paths, ∃ rest, x = start ++ rest

theorem commonInterval {first last middle}
    (sortedPaths : (first :: (middle ++ [last])).Pairwise Before) :
    covers (shared first last) (first :: (middle ++ [last])) := by
  obtain ⟨lo, ordered⟩ := List.pairwise_cons.mp sortedPaths
  have extremes := lo last (by simp)
  obtain ⟨_, _, _, _, _, eq1, eq2⟩ := firstDifference extremes
  intro x hx
  simp at hx
  rcases hx with rfl | hx | rfl
  · exact ⟨_, eq1⟩
  · have left := lo x (by simp [hx])
    have right := (List.pairwise_append.mp ordered).2.2 x hx last (by simp)
    rw [eq1] at left
    rw [eq2] at right
    exact between _ left right
  · exact ⟨_, eq2⟩

def tails (start : List Nat) (paths : List (List Nat)) :=
  paths.map (fun x => x.drop start.length)

theorem tailsOrdered {start paths} (ordered : paths.Pairwise Before) (agree : covers start paths) :
    (tails start paths).Pairwise Before := by
  apply List.pairwise_map.mpr
  refine ordered.imp_of_mem ?_
  intro x y hx hy lt
  obtain ⟨a, rfl⟩ := agree x hx
  obtain ⟨b, rfl⟩ := agree y hy
  rw [List.drop_left, List.drop_left]
  exact Before.strip start lt

theorem noTerminal {paths : List (List Nat)} (seen : paths.Pairwise Before) (many : 2 ≤ paths.length) :
    ∀ p ∈ paths, p ≠ [] := by
  cases paths with
  | nil => simp at many
  | cons a rest =>
    cases rest with
    | nil => simp at many
    | cons b rest =>
      have h := (List.pairwise_cons.mp seen).1
      intro p hp empty
      rcases List.mem_cons.mp hp with rfl | hp
      · have lt := h b (by simp)
        rw [empty] at lt
        cases lt
      · have lt := h p hp
        rw [empty] at lt
        cases lt

end Ghost.ReceiptTrie

#print axioms Ghost.ReceiptTrie.Before.strict
#print axioms Ghost.ReceiptTrie.baselineSorted
#print axioms Ghost.ReceiptTrie.sameAsSort
#print axioms Ghost.ReceiptTrie.Before.strip
#print axioms Ghost.ReceiptTrie.Before.heads
#print axioms Ghost.ReceiptTrie.firstDifference
#print axioms Ghost.ReceiptTrie.between
#print axioms Ghost.ReceiptTrie.commonInterval
#print axioms Ghost.ReceiptTrie.tailsOrdered
#print axioms Ghost.ReceiptTrie.noTerminal
