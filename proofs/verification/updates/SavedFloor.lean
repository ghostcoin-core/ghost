import ReleaseTrust

namespace Ghost.Updates

inductive Cut where
  | before
  | approved
  | mirrored
  | active
  deriving DecidableEq, Repr

def publish (s : State) (r : Record) : Cut → State
  | .before => s
  | .approved => ⟨s.mirror,some r⟩
  | .mirrored | .active => ⟨r.build,some r⟩

/-- Progress includes preserving the same record on equal build
    numbers. Either the original receipt survives, or its successor
    preserves the authority and has a strictly higher build. -/
def Progress (s t : State) :=
  minimum s ≤ minimum t ∧
    ∀ a, s.approval = some a → ∃ b, t.approval = some b ∧ b.root = a.root ∧
      (b = a ∨ a.build < b.build)

variable {s t u : State} {r : Record} {running : Nat} {scheduled : Bool}

theorem unchanged (s : State) : Progress s s :=
  ⟨Nat.le_refl _,fun a h => ⟨a,h,rfl,Or.inl rfl⟩⟩

theorem through (a : Progress s t) (b : Progress t u) : Progress s u := by
  refine ⟨Nat.le_trans a.1 b.1,?_⟩
  intro v h
  obtain ⟨w,atT,root,next⟩ := a.2 v h
  obtain ⟨x,atU,key,last⟩ := b.2 w atT
  refine ⟨x,atU,key.trans root,?_⟩
  rcases next with rfl|lt
  · exact last
  rcases last with rfl|lt2
  · exact Or.inr lt
  exact Or.inr (Nat.lt_trans lt lt2)

theorem afterSave (h : admits s running scheduled r = true) {cut} (saved : cut ≠ Cut.before) :
    (publish s r cut).approval = some r ∧ minimum (publish s r cut) = r.build := by
  cases cut with
  | before => contradiction
  | approved =>
    exact ⟨rfl, Nat.max_eq_right (noDowngrade h).1⟩
  | mirrored | active => simp [publish,minimum]

theorem interrupted (h : admits s running scheduled r = true) (cut : Cut) :
    Progress s (publish s r cut) := by
  by_cases early : cut = .before
  · subst cut
    exact unchanged s
  obtain ⟨pinned,floor⟩ := afterSave h early
  refine ⟨floor.symm ▸ (noDowngrade h).2.1,?_⟩
  intro a prior
  have le := Nat.le_trans (floorSigned prior) (noDowngrade h).2.1
  exact ⟨r,pinned,(sameAuthority h prior).symm,
    (Nat.eq_or_lt_of_le le).imp_left (fun same => (sameApproval h prior same.symm).symm)⟩

theorem resumable (h : admits s running scheduled r = true) {cut} (saved : cut ≠ Cut.before)
    (auto : Bool) : admits (publish s r cut) running auto r = true := by
  obtain ⟨pinned,eq⟩ := afterSave h saved
  refine conditions.mpr ⟨?_,Nat.le_of_eq eq,(noDowngrade h).2.2,fun _ => pinned⟩
  simp [enrolled,pinned]

theorem uniqueRetry (h : admits s running scheduled r = true) {cut} (saved : cut ≠ Cut.before)
    {next : Record} {version auto}
    (again : admits (publish s r cut) version auto next = true)
    (equal : next.build = r.build) : next = r :=
  (sameApproval again (afterSave h saved).1 equal).symm

theorem recordBeforeRun (s : State) (r : Record) :
    publish s r .active = publish s r .mirrored ∧ (publish s r .active).approval = some r :=
  ⟨rfl,rfl⟩

end Ghost.Updates

#print axioms Ghost.Updates.unchanged
#print axioms Ghost.Updates.through
#print axioms Ghost.Updates.afterSave
#print axioms Ghost.Updates.interrupted
#print axioms Ghost.Updates.resumable
#print axioms Ghost.Updates.uniqueRetry
#print axioms Ghost.Updates.recordBeforeRun
