import ReceiptIntervals

/- The low/high cursor loop groups one consecutive run per nibble.
   Model the unconsumed interval by its suffix. -/
namespace Ghost.ReceiptTrie

def current (p : List Nat) := p.headD 16

def matching (n : Nat) (p : List Nat) := current p == n

def runs (start : Nat) : Nat → List (List Nat) → List (List (List Nat)) × List (List Nat)
  | 0, xs => ([], xs)
  | k + 1, xs =>
    let tail := runs (start + 1) k (xs.dropWhile (matching start))
    (xs.takeWhile (matching start) :: tail.1, tail.2)

def groups (start count : Nat) (xs : List (List Nat)) :=
  (List.range' start count).map (fun n => xs.filter (matching n))

theorem runsExact (start count : Nat) (xs : List (List Nat)) :
    (runs start count xs).1.flatten ++ (runs start count xs).2 = xs := by
  induction count generalizing start xs with
  | zero => rfl
  | succ count ih =>
    simp only [runs, List.flatten_cons, List.append_assoc, ih, List.takeWhile_append_dropWhile]

def increasing (xs : List (List Nat)) := xs.Pairwise (fun x y => current x ≤ current y)

theorem nextRun {xs : List (List Nat)} {b : Nat} (sortedDigits : increasing xs)
    (floor : ∀ x ∈ xs, b ≤ current x) :
    xs.takeWhile (matching b) = xs.filter (matching b) ∧
    xs.dropWhile (matching b) = xs.filter (fun x => !(matching b x)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨lo, ordered⟩ := List.pairwise_cons.mp sortedDigits
    have d := floor x (by simp)
    by_cases equal : current x = b
    · have eq : matching b x = true := by simp [matching, equal]
      obtain ⟨a, c⟩ := ih ordered (by intro y hy; exact floor y (by simp [hy]))
      simp [eq, a, c]
    · have none : ∀ y ∈ (x :: xs), matching b y = false := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp [matching, equal]
        · have step := lo y hy
          simp [matching, show current y ≠ b by omega]
      have a : (x :: xs).filter (matching b) = [] :=
        List.filter_eq_nil_iff.mpr (by intro y hy; simp [none y hy])
      have c : (x :: xs).filter (fun y => !(matching b y)) = x :: xs :=
        List.filter_eq_self.mpr (by intro y hy; simp [none y hy])
      rw [a, c, List.takeWhile_cons, List.dropWhile_cons, none x (by simp)]
      simp

theorem runGroups {xs : List (List Nat)} {b count : Nat} (order : increasing xs)
    (bounds : ∀ x ∈ xs, b ≤ current x ∧ current x < b + count) :
    runs b count xs = (groups b count xs, []) := by
  induction count generalizing b xs with
  | zero =>
    have empty : xs = [] := by
      cases xs with
      | nil => rfl
      | cons x _ => have h := bounds x (by simp); omega
    simp [runs, empty, groups]
  | succ k ih =>
    obtain ⟨a, c⟩ := nextRun order (by intro x h; exact (bounds x h).1)
    let rest := xs.filter (fun x => !(matching b x))
    have order' : increasing rest := List.Pairwise.filter _ order
    have limits : ∀ x ∈ rest, b + 1 ≤ current x ∧ current x < b + 1 + k := by
      intro x hx
      obtain ⟨inside, unequal⟩ := List.mem_filter.mp hx
      have r := bounds x inside
      simp [matching] at unequal
      omega
    have tail : groups (b + 1) k rest = groups (b + 1) k xs := by
      apply List.map_congr_left
      intro n hn
      obtain ⟨i, _, e⟩ := List.mem_range'.mp hn
      unfold rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases eq : current x = n
      · simp [matching, eq, show n ≠ b by omega]
      · simp [matching, eq]
    have step := ih order' limits
    rw [tail] at step
    rw [runs, c, a, step]
    simp [groups, List.range'_succ]

def valid (paths : List (List Nat)) :=
  paths.Pairwise Before ∧ ∀ p ∈ paths, ∀ nibble ∈ p, nibble < 16

theorem inputValid {n : Nat} (bound : n ≤ 2^64) : valid ((visits n).map key) := by
  refine ⟨sorted n bound, ?_⟩
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have lt := List.mem_range.mp ((visitsAll n).mem_iff.mp hi)
  exact (keyBounds (Nat.lt_of_lt_of_le lt bound)).2.2

theorem validTails {xs start} (ok : valid xs) (all : covers start xs) :
    valid (tails start xs) := by
  refine ⟨tailsOrdered ok.1 all, ?_⟩
  intro p hp i hi
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  exact ok.2 x hx i (List.mem_of_mem_drop hi)

theorem branchPartition {xs} (ok : valid xs) (many : 2 ≤ xs.length) :
    runs 0 16 xs = (groups 0 16 xs, []) := by
  have nonempty := noTerminal ok.1 many
  apply runGroups
  · refine ok.1.imp_of_mem ?_
    intro x y hx hy before
    cases x with
    | nil => exact False.elim (nonempty _ hx rfl)
    | cons a us =>
      cases y with
      | nil => exact False.elim (nonempty _ hy rfl)
      | cons b vs => exact before.heads
  · intro x hx
    refine ⟨Nat.zero_le _, ?_⟩
    cases x with
    | nil => exact False.elim (nonempty _ hx rfl)
    | cons a us => exact ok.2 _ hx a (by simp)

theorem branchCoverage {xs} (ok : valid xs) (many : 2 ≤ xs.length) :
    (groups 0 16 xs).flatten = xs ∧ (groups 0 16 xs).length = 16 := by
  have h := runsExact 0 16 xs
  rw [branchPartition ok many] at h
  exact ⟨by simpa using h, by simp [groups]⟩

theorem childValid {xs} (ok : valid xs) (many : 2 ≤ xs.length) (n : Nat) :
    valid (tails [n] (xs.filter (matching n))) := by
  apply validTails
  · exact ⟨List.Pairwise.filter _ ok.1, fun p hp => ok.2 p (List.mem_filter.mp hp).1⟩
  intro p hp
  obtain ⟨inside, h⟩ := List.mem_filter.mp hp
  cases p with
  | nil => exact False.elim (noTerminal ok.1 many _ inside rfl)
  | cons a rest =>
    have e : a = n := beq_iff_eq.mp h
    exact ⟨rest, by rw [e]; rfl⟩

end Ghost.ReceiptTrie

#print axioms Ghost.ReceiptTrie.runsExact
#print axioms Ghost.ReceiptTrie.nextRun
#print axioms Ghost.ReceiptTrie.runGroups
#print axioms Ghost.ReceiptTrie.inputValid
#print axioms Ghost.ReceiptTrie.validTails
#print axioms Ghost.ReceiptTrie.branchPartition
#print axioms Ghost.ReceiptTrie.branchCoverage
#print axioms Ghost.ReceiptTrie.childValid
