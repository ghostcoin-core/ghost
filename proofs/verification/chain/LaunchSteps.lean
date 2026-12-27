import LaunchRule

/- The node follows parent links from newest to oldest to get the
   timestamps. Its greatest-work pass reads nodes in input order. -/
namespace Ghost.Supply

/-- The sixth timestamp in sorted order, once all eleven are known. -/
def parentMedian (recent : List Nat) : Option Nat :=
  if h : 11 ≤ recent.length then
    some (((recent.take 11).mergeSort)[5]'(by simp; omega))
  else none

theorem medianKnown (recent : List Nat) :
    (parentMedian recent).isSome ↔ 11 ≤ recent.length := by
  unfold parentMedian
  split <;> simp_all

/-- In a sorted list, the item at position k meets a threshold exactly
    when at most k items fall below it. No timestamps need be distinct. -/
theorem thresholdRank (xs : List Nat) (sorted : xs.Pairwise (· ≤ ·))
    (time k : Nat) (range : k < xs.length) :
    time ≤ xs[k] ↔ xs.length ≤ (xs.filter (time ≤ ·)).length + k := by
  induction xs generalizing k with
  | nil => simp at range
  | cons x xs ih =>
    obtain ⟨low, tail⟩ := List.pairwise_cons.mp sorted
    by_cases enough : time ≤ x
    · have all : ∀ y ∈ x :: xs, time ≤ y := by
        intro y mem
        rcases List.mem_cons.mp mem with rfl | hy
        · exact enough
        · exact Nat.le_trans enough (low y hy)
      have same : ((x :: xs).filter (time ≤ ·)) = x :: xs :=
        List.filter_eq_self.mpr (by simpa using all)
      rw [same]
      exact iff_of_true (all _ (List.getElem_mem range)) (by omega)
    · rw [List.filter_cons_of_neg (by simpa using enough)]
      simp only [List.length_cons] at range ⊢
      cases k with
      | zero =>
        have bound := List.length_filter_le (fun y => decide (time ≤ y)) xs
        simp only [List.getElem_cons_zero]
        omega
      | succ i =>
        rw [List.getElem_cons_succ, ih tail i (by omega)]
        omega

theorem medianThreshold {recent : List Nat} {median : Nat}
    (known : parentMedian recent = some median) (time : Nat) :
    time ≤ median ↔ 6 ≤ ((recent.take 11).filter (time ≤ ·)).length := by
  unfold parentMedian at known
  split at known
  · next complete =>
    have width : (recent.take 11).length = 11 := by simp; omega
    have perm := List.mergeSort_perm (recent.take 11) (fun a b => decide (a ≤ b))
    have ordered : ((recent.take 11).mergeSort).Pairwise (· ≤ ·) := by
      have h := List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b))
        (by simp; omega) (by simp; omega) (recent.take 11)
      simpa using h
    obtain rfl := Option.some.inj known
    rw [thresholdRank _ ordered time, perm.length_eq, width, (perm.filter _).length_eq]
    omega
  · contradiction

/-- Check a proposed median using counts only. A value m is exact
    when six timestamps reach m but fewer than six reach m + 1. -/
def medianMatches (recent : List Nat) : Option Nat → Bool
  | none => decide (recent.length < 11)
  | some m =>
    let above := fun threshold => ((recent.take 11).filter (threshold ≤ ·)).length
    decide (11 ≤ recent.length ∧ 6 ≤ above m ∧ above (m+1) < 6)

theorem medianMatchesExactly (recent : List Nat) (proposed : Option Nat) :
    medianMatches recent proposed = true ↔ parentMedian recent = proposed := by
  have enough := medianKnown recent
  cases h : parentMedian recent with
  | none =>
    rw [h] at enough
    have short : recent.length < 11 := by simpa using enough
    cases proposed <;> simp [medianMatches, short, Nat.not_le.mpr short]
  | some n =>
    rw [h] at enough
    have full : 11 ≤ recent.length := enough.mp rfl
    cases proposed with
    | none => simp [medianMatches, Nat.not_lt.mpr full]
    | some m =>
      have lo := medianThreshold h m
      have hi := medianThreshold h (m+1)
      simp only [medianMatches, decide_eq_true_eq, Option.some.injEq]
      omega

/-- The running list in selectBlock resets on greater work and retains
    all ties in file order. A shorter or longer branch can have more work. -/
def addTip (best : List BitcoinTip) (t : BitcoinTip) : List BitcoinTip :=
  match best with
  | [] => [t]
  | b :: _ =>
    if b.work < t.work then [t]
    else if b.work = t.work then best ++ [t] else best

theorem leaderExists (xs : List BitcoinTip) (someTip : xs ≠ []) :
    ∃ t, t ∈ leaders xs := by
  induction xs with
  | nil => contradiction
  | cons t ts ih =>
    by_cases empty : ts = []
    · subst ts
      exact ⟨t, by simp [leaderExactly]⟩
    obtain ⟨b, top⟩ := ih empty
    obtain ⟨mem, max⟩ := leaderExactly.mp top
    rcases Nat.le_total t.work b.work with le | le
    · exact ⟨b, leaderExactly.mpr ⟨by simp [mem], by simpa using And.intro le max⟩⟩
    · refine ⟨t, leaderExactly.mpr ⟨by simp, ?_⟩⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Nat.le_refl _
      · exact Nat.le_trans (max _ hu) le

theorem addLeader (xs : List BitcoinTip) (t : BitcoinTip) :
    addTip (leaders xs) t = leaders (xs ++ [t]) := by
  have splitLast : leaders (xs ++ [t]) =
      (leaders xs).filter (fun u => decide (t.work ≤ u.work)) ++
        (if xs.all (fun u => decide (u.work ≤ t.work)) then [t] else []) := by
    simp [leaders, List.filter_append, List.all_append, List.filter_filter, List.filter_cons, Bool.and_comm]
  rw [splitLast]
  cases h : leaders xs with
  | nil =>
    have empty : xs = [] := by
      apply Classical.byContradiction
      intro nonempty
      obtain ⟨b, hb⟩ := leaderExists xs nonempty
      simp [h] at hb
    simp [addTip, empty]
  | cons b rest =>
    have top := leaderExactly.mp (show b ∈ leaders xs by simp [h])
    have all : (xs.all fun u => decide (u.work ≤ t.work)) = true ↔ b.work ≤ t.work := by
      simp only [List.all_eq_true, decide_eq_true_eq]
      exact ⟨fun ok => ok _ top.1, fun le u hu => Nat.le_trans (top.2 u hu) le⟩
    have equal : ∀ u ∈ b :: rest, u.work = b.work := by
      intro u mem
      rw [← h] at mem
      obtain ⟨inXs, atTop⟩ := leaderExactly.mp mem
      exact Nat.le_antisymm (top.2 _ inXs) (atTop _ top.1)
    by_cases larger : b.work < t.work
    · have noneLeft : (b :: rest).filter (fun u => decide (t.work ≤ u.work)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro u hu
        simp [equal u hu, Nat.not_le.mpr larger]
      rw [noneLeft, if_pos (all.mpr (Nat.le_of_lt larger))]
      simp [addTip, larger]
    · have keep : (b :: rest).filter (fun u => decide (t.work ≤ u.work)) = b :: rest := by
        apply List.filter_eq_self.mpr
        intro u hu
        simp [equal u hu, Nat.le_of_not_lt larger]
      rw [keep]
      by_cases tie : b.work = t.work
      · rw [if_pos (all.mpr (Nat.le_of_eq tie))]
        simp [addTip, tie]
      · rw [if_neg (mt all.mp (by omega))]
        simp [addTip, larger, tie]

theorem continueLeaders (seen pending : List BitcoinTip) :
    pending.foldl addTip (leaders seen) = leaders (seen ++ pending) := by
  induction pending generalizing seen with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons, addLeader, ih]
    simp

theorem scanLeaders (xs : List BitcoinTip) : xs.foldl addTip [] = leaders xs := by
  simpa [show leaders [] = [] from rfl] using continueLeaders [] xs

theorem anchorCriterion (time : Nat) (xs : List BitcoinTip) (block : Anchor) :
    chooseAnchor time xs = some block ↔
    (∃ t, t ∈ leaders xs) ∧ ∀ t ∈ leaders xs, selectAnchor time t.branch = some block := by
  constructor
  · intro ok
    obtain ⟨has, agree⟩ := heaviestAgree ok
    refine ⟨?_, agree⟩
    cases h : leaders xs with
    | nil => exact False.elim (has h)
    | cons t _ => exact ⟨t, by simp⟩
  · rintro ⟨⟨b, mem⟩, agree⟩
    unfold chooseAnchor
    cases h : leaders xs with
    | nil => simp [h] at mem
    | cons t ts =>
      rw [h] at agree
      have hit := agree t (by simp)
      have others : ∀ u ∈ ts, selectAnchor time u.branch = some block :=
        fun u hu => agree u (by simp [hu])
      simpa [hit, List.all_eq_true] using others

/-- The first tip may report a different depth. The selected block or
    refusal depends only on agreement among the greatest-work branches. -/
theorem sameLeaders {xs ys : List BitcoinTip}
    (same : ∀ t, t ∈ leaders xs ↔ t ∈ leaders ys) (time : Nat) :
    chooseAnchor time xs = chooseAnchor time ys := by
  apply Option.ext
  intro b
  simp only [anchorCriterion, same]

theorem tipOrder {xs ys : List BitcoinTip} (perm : xs.Perm ys) (time : Nat) :
    chooseAnchor time xs = chooseAnchor time ys := by
  apply sameLeaders
  intro t
  simp only [leaderExactly, perm.mem_iff]

theorem lowerWorkIgnored {xs : List BitcoinTip} {b : BitcoinTip} (mem : b ∈ xs)
    (t : BitcoinTip) (lower : t.work < b.work) (time : Nat) :
    chooseAnchor time (xs ++ [t]) = chooseAnchor time xs := by
  apply sameLeaders
  intro u
  simp only [leaderExactly, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨inList, best⟩
    have upper := best b (Or.inl mem)
    exact ⟨inList.resolve_right (by intro same; subst u; omega),
      fun v hv => best v (Or.inl hv)⟩
  · rintro ⟨hu, best⟩
    refine ⟨Or.inl hu, ?_⟩
    rintro v (hv | rfl)
    · exact best v hv
    · exact Nat.le_trans (Nat.le_of_lt lower) (best b mem)

end Ghost.Supply

#print axioms Ghost.Supply.medianKnown
#print axioms Ghost.Supply.thresholdRank
#print axioms Ghost.Supply.medianThreshold
#print axioms Ghost.Supply.medianMatchesExactly
#print axioms Ghost.Supply.leaderExists
#print axioms Ghost.Supply.addLeader
#print axioms Ghost.Supply.continueLeaders
#print axioms Ghost.Supply.scanLeaders
#print axioms Ghost.Supply.anchorCriterion
#print axioms Ghost.Supply.sameLeaders
#print axioms Ghost.Supply.tipOrder
#print axioms Ghost.Supply.lowerWorkIgnored
