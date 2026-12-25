import Snapshot

namespace Ghost.Rollback

-- Every tested midpoint lies in the current interval. Starting with n
-- iterations is sufficient even on an arbitrary predicate. The result n
-- means no candidate. Its revision must never be read.
theorem bisectRange (f : Nat → Bool) (fuel i j : Nat) (h : i ≤ j) :
    i ≤ bisect f fuel i j ∧ bisect f fuel i j ≤ j := by
  induction fuel generalizing i j with
  | zero => exact ⟨Nat.le_refl _, h⟩
  | succ fuel ih =>
    rw [bisect]
    split
    · dsimp only
      split
      · have := ih ((i + j) / 2 + 1) j (by omega)
        omega
      · have := ih i ((i + j) / 2) (by omega)
        omega
    · exact ⟨Nat.le_refl _, h⟩

theorem bisectBoundary (f : Nat → Bool) (k fuel i j : Nat)
    (bounds : i ≤ k ∧ k ≤ j) (enough : j - i ≤ fuel)
    (cut : ∀ q, i ≤ q → q < j → (f q = true ↔ k ≤ q)) :
    bisect f fuel i j = k := by
  induction fuel generalizing i j with
  | zero => simp only [bisect]; omega
  | succ fuel ih =>
    rw [bisect]
    split
    · dsimp only
      let h := (i + j) / 2
      have inRange : i ≤ h ∧ h < j := by unfold h; omega
      have found := cut h inRange.1 inRange.2
      by_cases hk : k ≤ h
      · rw [found.mpr hk]
        exact ih i h ⟨bounds.1, hk⟩ (by omega) (fun q lo hi => cut q lo (by omega))
      · have low : f h = false := Bool.eq_false_iff.mpr (fun ht => hk (found.mp ht))
        rw [low]
        exact ih (h+1) j ⟨by omega, bounds.2⟩ (by omega) (fun q lo hi => cut q (by omega) hi)
    · omega

theorem searchBoundary (n k : Nat) (f : Nat → Bool) (hk : k ≤ n)
    (cut : ∀ q, q < n → (f q = true ↔ k ≤ q)) : search n f = k :=
  bisectBoundary f k n 0 n ⟨Nat.zero_le _, hk⟩ (by omega) (fun q _ => cut q)

theorem searchLive (early : List Revision) (r : Revision) (late : List Revision)
    (lower : ∀ a ∈ early, a.id < r.id) (upper : ∀ a ∈ late, r.id < a.id) :
    let rs := early ++ r :: late
    search rs.length (fun i => decide ((rs[i]?.getD default).id >= r.id)) = early.length := by
  dsimp only
  apply searchBoundary _ _ _ (by simp)
  intro q hq
  simp only [decide_eq_true_eq, ge_iff_le]
  by_cases h : q < early.length
  · rw [List.getElem?_append_left h, List.getElem?_eq_getElem h, Option.getD_some]
    have := lower _ (List.getElem_mem h)
    omega
  · rw [List.getElem?_append_right (Nat.le_of_not_gt h)]
    simp only [List.length_append, List.length_cons] at hq
    cases eq : q - early.length with
    | zero => simp; omega
    | succ n =>
      have hn : n < late.length := by omega
      simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hn, Option.getD_some]
      have := upper _ (List.getElem_mem hn)
      omega

-- A rollback consumes its target and all later snapshots, not just snapshots
-- with larger journal indices. Several revisions may have the same index.
theorem revertLive (s : Database) (early : List Revision) (r : Revision)
    (late : List Revision) (layout : s.validRevisions = early ++ r :: late)
    (lower : ∀ a ∈ early, a.id < r.id) (upper : ∀ a ∈ late, r.id < a.id) :
    revert s r.id = some { s with
      journal := rewind s.journal r.journalIndex,
      validRevisions := early } := by
  unfold revert
  rw [layout, searchLive early r late lower upper]
  simp

theorem revertMissing (s : Database) (id : Nat) (h : ∀ r ∈ s.validRevisions, r.id ≠ id) :
    revert s id = none := by
  unfold revert
  let f := fun i : Nat => decide ((s.validRevisions[i]?.getD default).id >= id)
  let idx := search s.validRevisions.length f
  have bound : idx ≤ s.validRevisions.length :=
    (bisectRange f _ 0 _ (Nat.zero_le _)).2
  change (if (idx == s.validRevisions.length || (s.validRevisions[idx]?.getD default).id != id)
    then none else _) = none
  split
  · rfl
  next hbad =>
    have ire : idx < s.validRevisions.length := by
      have ne : idx ≠ s.validRevisions.length := fun e => hbad (by simp [e])
      omega
    exact False.elim (hbad (by
      rw [List.getElem?_eq_getElem ire, Option.getD_some]
      simp [h _ (List.getElem_mem ire)]))

theorem clearInvalidates (s : Database) (id : Nat) : revert (clear s) id = none := by
  apply revertMissing
  simp [clear]

end Ghost.Rollback

#print axioms Ghost.Rollback.bisectRange
#print axioms Ghost.Rollback.bisectBoundary
#print axioms Ghost.Rollback.searchBoundary
#print axioms Ghost.Rollback.searchLive
#print axioms Ghost.Rollback.revertLive
#print axioms Ghost.Rollback.revertMissing
#print axioms Ghost.Rollback.clearInvalidates
