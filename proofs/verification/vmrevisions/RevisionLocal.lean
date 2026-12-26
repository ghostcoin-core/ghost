import SharedRevisions
import StatefulInspect

namespace Ghost.VMRevisions

open Ghost.VMFlow
open Ghost.VMStateful (Request Run Frame Part walk play finish allowed denied deniedWork)
open Ghost.VMShared (localOnly localStep localStore localWalk SingleCall)
open Ghost.VMCalls (copyRun)
open Ghost.Rollback (Reference)

variable {p : Program} {x : Part} {s : Machine} {a n : Nat} {f : Frame} {ro : Bool}

-- A successful local walk did not cross the first static write guard.
-- Its prefix therefore has exactly the existing mutable walk's edits.
theorem regular (ran : walk p a ro n s = some x) : walk p a false n s = some x := by
  induction n generalizing s x with
  | zero => exact ran
  | succ n ih =>
    simp only [walk] at ran ⊢
    split at ran
    · contradiction
    next gate =>
      have ok : allowed (opcode p s) := by
        have both : allowed (opcode p s) ∧ denied ro p s = false := by simpa using gate
        exact both.1
      have passes : (!allowed (opcode p s) || denied false p s) = false := by simp [ok,denied]
      split at ran
      · contradiction
      next t move =>
        obtain ⟨tail,rest,rfl⟩ := Option.map_eq_some_iff.mp ran
        simp only [passes,Bool.false_eq_true,↓reduceIte,ih rest,Option.map_some]

theorem deniedLocal (p : Program) (a : Nat) (s : Machine) : localOnly (deniedWork p a s) := by
  unfold deniedWork
  split
  · exact localStore _ _ _ _ _ _ _ _
  · rfl

theorem flatChild (ran : play p a ro n s = some f) : localOnly f.body := by
  obtain ⟨x,first,stop⟩ := Option.bind_eq_some_iff.mp ran
  have early := localWalk (regular first)
  simp only [finish] at stop
  split at stop
  · contradiction
  next ok =>
    split at stop
    · cases stop
      exact Bool.and_eq_true_iff.mpr ⟨early,localStep p a x.last (by simpa using ok)⟩
    · split at stop
      · cases stop
        exact Bool.and_eq_true_iff.mpr ⟨early,deniedLocal p a x.last⟩
      · contradiction

theorem single {storage : VMStateful.TargetState} {budget : Nat} {cuts : VMStateful.Cuts} {tr : Run}
    (ran : VMStateful.replay p storage budget cuts = some tr) : SingleCall tr := by
  obtain ⟨x,first,rest⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at rest
  split at rest
  · contradiction
  obtain ⟨f,second,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨tail,third,endEq⟩ := Option.bind_eq_some_iff.mp rest
  cases endEq
  exact ⟨localWalk first,flatChild second,VMShared.localPlay third⟩

theorem suffix {w : VMCalls.Work} (r : Reference) (edits : localOnly w) :
    ∃ added, (copyRun r w).current.entries = r.current.entries ++ added := by
  induction w generalizing r with
  | skip => exact ⟨[],(List.append_nil _).symm⟩
  | edit x =>
    simp only [copyRun,Rollback.applyEdit]
    split
    · exact ⟨[],(List.append_nil _).symm⟩
    · exact ⟨_,rfl⟩
  | pair a b left right =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp edits
    obtain ⟨xs,pre⟩ := left r first
    obtain ⟨ys,post⟩ := right (copyRun r a) last
    exact ⟨xs ++ ys,by rw [copyRun,post,pre,List.append_assoc]⟩
  | scope => contradiction

end Ghost.VMRevisions

#print axioms Ghost.VMRevisions.regular
#print axioms Ghost.VMRevisions.deniedLocal
#print axioms Ghost.VMRevisions.flatChild
#print axioms Ghost.VMRevisions.single
#print axioms Ghost.VMRevisions.suffix
