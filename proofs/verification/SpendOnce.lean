import MarkerStep

/- One selected branch, projected to the ordinary spend-marker slots.
   Storage outside this projection is unconstrained. Other checks may fail,
   and a transaction reverted at any stage has no retained effect. -/

namespace Ghost.Spend

structure Spend where
  action : Action
  marker : Word

def Spend.slot (x : Spend) : Slot := (account x.action, x.marker)

inductive Event where
  | commit
  | refused (request : Spend)
  | reverted (request : Spend)
  | attempt (request : Spend)

-- An attempt has passed the other checks. The projected guard can still
-- refuse it. Only an accepted transaction contributes to the output list.
def step (s : Store) : Event → Option (Spend × Store)
  | .attempt x => (markSpent s x.slot).map (fun next => (x, next))
  | _ => none

def run (s : Store) : List Event → Store × List Spend
  | [] => (s, [])
  | e :: es =>
    match step s e with
    | none => run s es
    | some (x, next) =>
      let tail := run next es
      (tail.1, x :: tail.2)

def used (s : Store) (p : Slot) : Nat := if s p = 0 then 0 else 1

private theorem oneStep {s next : Store} {x : Spend} {e : Event}
    (h : step s e = some (x, next)) (p : Slot) :
    used next p = used s p + (if x.slot = p then 1 else 0) := by
  cases e with
  | commit | refused | reverted => simp [step] at h
  | attempt y =>
    simp only [step, markSpent] at h
    split at h
    · contradiction
    next fresh =>
      split at h
      · contradiction
      next =>
        simp at h
        rcases h with ⟨rfl, rfl⟩
        by_cases eq : y.slot = p
        · subst p
          simp at fresh
          simp [used, fresh]
        · simp [used, eq, Ne.symm eq]

-- The node also writes tree metadata. To check one slot p we need no
-- equality between complete stores. Even p can change from zero to nonzero
-- or from one nonzero word to another. Between steps the only required
-- property is that a nonzero value at p cannot be cleared.
inductive Recorded (p : Slot) : Store → List Event → List Spend → Store → Prop where
  | done (s : Store) : Recorded p s [] [] s
  | skip {s e next es wins final}
      (noWin : step s e = none)
      (kept : used s p ≤ used next p)
      (tail : Recorded p next es wins final) :
      Recorded p s (e :: es) wins final
  | accept {s e x wrote next es wins final}
      (win : step s e = some (x, wrote))
      (kept : used wrote p ≤ used next p)
      (tail : Recorded p next es wins final) :
      Recorded p s (e :: es) (x :: wins) final

private theorem recordedBound {p s events wins final}
    (trace : Recorded p s events wins final) :
    used s p + (wins.map Spend.slot).count p ≤ used final p := by
  induction trace with
  | done => simp
  | skip _ _ _ ih => omega
  | @accept _ _ x _ _ _ _ _ win _ _ ih =>
    have update := oneStep win p
    by_cases eq : x.slot = p
    · simp only [List.map_cons, eq, List.count_cons_self]
      rw [if_pos eq] at update
      omega
    · simp only [List.map_cons, List.count_cons_of_ne eq]
      rw [if_neg eq] at update
      omega

theorem recordedOccupied {p s events wins final} (trace : Recorded p s events wins final)
    (seen : p ∈ wins.map Spend.slot) : final p ≠ 0 := by
  have bound := recordedBound trace
  have pos := List.count_pos_iff.mpr seen
  intro empty
  unfold used at bound
  rw [if_pos empty] at bound
  omega

theorem recordedOnce {p s events wins final} (trace : Recorded p s events wins final) :
    used s p + (wins.map Spend.slot).count p ≤ 1 := by
  apply Nat.le_trans (recordedBound trace)
  unfold used
  split <;> omega

-- For every slot, initial use plus the exact number of accepted spends
-- equals final use. In particular a preexisting nonzero value, even one
-- other than the value written by the node, leaves no room for a success.
theorem accounting (s : Store) (events : List Event) (p : Slot) :
    used s p + ((run s events).2.map Spend.slot).count p =
      used (run s events).1 p := by
  induction events generalizing s with
  | nil => simp [run]
  | cons e es ih =>
    rw [run]
    cases h : step s e with
    | none => exact ih s
    | some a =>
      obtain ⟨x, next⟩ := a
      have update := oneStep h p
      have tail := ih next
      by_cases eq : x.slot = p
      · simp only [List.map_cons, eq, List.count_cons_self]
        rw [if_pos eq] at update
        omega
      · simp only [List.map_cons, List.count_cons_of_ne eq]
        rw [if_neg eq] at update
        omega

theorem spendOnce (s : Store) (events : List Event) :
    ((run s events).2.map Spend.slot).Nodup := by
  apply List.nodup_iff_count.mpr
  intro p
  have h := accounting s events p
  unfold used at h
  split at h <;> split at h <;> omega

theorem alreadyUsed (s : Store) (events : List Event) (p : Slot) (h : s p ≠ 0) :
    p ∉ (run s events).2.map Spend.slot := by
  apply List.count_eq_zero.mp
  have eq := accounting s events p
  unfold used at eq
  rw [if_neg h] at eq
  split at eq <;> omega

-- A success anywhere in a prefix rules out a later success in any
-- continuation of that branch. Sibling branches start from their own state.
theorem consumed (s : Store) (prior rest : List Event) (p : Slot)
    (win : p ∈ (run s prior).2.map Spend.slot) :
    p ∉ (run (run s prior).1 rest).2.map Spend.slot := by
  apply alreadyUsed
  intro empty
  have pos := List.count_pos_iff.mpr win
  have eq := accounting s prior p
  unfold used at eq
  rw [if_pos empty] at eq
  omega

private theorem sameSlot {xs : List Spend} {a b : Spend}
    (hd : (xs.map Spend.slot).Nodup) (ha : a ∈ xs) (hb : b ∈ xs)
    (eq : a.slot = b.slot) : a = b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have ⟨absent, rest⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp ha with rfl | left <;>
      rcases List.mem_cons.mp hb with rfl | right
    · rfl
    · exact False.elim (absent (List.mem_map.mpr ⟨b, right, eq.symm⟩))
    · exact False.elim (absent (List.mem_map.mpr ⟨a, left, eq⟩))
    · exact ih rest left right

theorem releaseExcludesRevoke (s : Store) (events : List Event) (m : Word) :
    ¬ (⟨.release, m⟩ ∈ (run s events).2 ∧ ⟨.revoke, m⟩ ∈ (run s events).2) := by
  rintro ⟨released, revoked⟩
  have impossible := sameSlot (spendOnce s events) released revoked rfl
  cases impossible

-- The model admits successes, including in either order of competing
-- requests. The first eligible one wins when only its marker is at issue.
theorem firstWins (s : Store) (a b : Spend) (same : a.slot = b.slot)
    (fresh : s a.slot = 0) (valid : a.marker ≠ 0) :
    (run s [.attempt a, .attempt b]).2 = [a] := by
  have nz : a.slot.2 ≠ 0 := valid
  simp at nz fresh
  simp [run, step, markSpent, ← same, fresh, nz]

-- A coin and data can use the same word independently. Rejecting every
-- use of that word, even on the other account, would fail this check.
theorem separateAccounts (m : Word) (valid : m ≠ 0) :
    let c : Spend := ⟨.coin, m⟩
    let d : Spend := ⟨.release, m⟩
    (run (fun _ => 0) [.attempt c, .attempt d]).2 = [c, d] := by
  have diff : dataAccount ≠ coinAccount := by decide
  simp at valid
  simp [run, step, markSpent, Spend.slot, account, valid, diff]

end Ghost.Spend

#print axioms Ghost.Spend.recordedOccupied
#print axioms Ghost.Spend.recordedOnce
#print axioms Ghost.Spend.accounting
#print axioms Ghost.Spend.spendOnce
#print axioms Ghost.Spend.alreadyUsed
#print axioms Ghost.Spend.consumed
#print axioms Ghost.Spend.releaseExcludesRevoke
#print axioms Ghost.Spend.firstWins
#print axioms Ghost.Spend.separateAccounts
