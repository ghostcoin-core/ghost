import ValueMachine

namespace Ghost.ValueFlow

variable {a b c : View} {m n : Machine} {ps qs : List Op}

theorem sequence (left : inspect a ps = some b) (right : inspect b qs = some c) :
    inspect a (ps ++ qs) = some c := by
  unfold inspect at left
  rw [inspect,append,left]
  exact right

theorem splitAt (h : inspect a (ps ++ qs) = some c) :
    ∃ b, inspect a ps = some b ∧ inspect b qs = some c := by
  rw [inspect,append] at h
  exact Option.bind_eq_some_iff.mp h

theorem exactRun (start : observe m = a) (ok : inspect a ps = some b) :
    ∃ n, run m ps = some n ∧ observe n = b := by
  induction ps generalizing a m with
  | nil =>
    change some a = some b at ok
    exact ⟨m,rfl,start.trans (Option.some.inj ok)⟩
  | cons p ps ih =>
    rw [← start,inspect,interpret] at ok
    obtain ⟨c,first,later⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨k,done,eq⟩ := exactWrite first
    obtain ⟨n,rest,last⟩ := ih eq later
    refine ⟨n,?_,last⟩
    rw [run,interpret,done]
    exact rest

theorem uniqueView (start : observe m = a) (ok : inspect a ps = some b)
    (done : run m ps = some n) : observe n = b := by
  obtain ⟨k,h,eq⟩ := exactRun start ok
  rw [done] at h
  cases h
  exact eq

theorem exactPrefix (start : observe m = a) (ok : inspect a (ps ++ qs) = some b) :
    ∃ k n c, run m ps = some k ∧ run k qs = some n ∧
      inspect a ps = some c ∧ observe k = c ∧ inspect c qs = some b ∧ observe n = b := by
  obtain ⟨c,f,g⟩ := splitAt ok
  obtain ⟨k,l,h⟩ := exactRun start f
  obtain ⟨n,r,e⟩ := exactRun h g
  exact ⟨k,n,c,l,r,f,h,g,e⟩

-- The caller chooses whether to keep the frame. Failing a counter
-- helper discards the entire frame, including earlier account changes.
def commit (keep : Bool) (s : Machine) (program : List Op) : Machine :=
  if keep then (run s program).getD s else s

theorem outerRollback (s : Machine) (program : List Op) : commit false s program = s := rfl

theorem keepAll (start : observe m = a) (ok : inspect a ps = some b) :
    observe (commit true m ps) = b := by
  obtain ⟨n,h,e⟩ := exactRun start ok
  simp [commit,h,e]

theorem dropPrefix (failed : run m ps = none) (keep : Bool) :
    commit keep m (ps ++ qs) = m := by
  unfold commit run
  unfold run at failed
  rw [append,failed]
  cases keep <;> rfl

theorem dropOnFailure {p : Op} (first : run m ps = some n) (failed : write n p = none) :
    commit true m (ps ++ p :: qs) = m := by
  unfold commit run
  unfold run at first
  rw [append,first]
  simp [interpret,failed]

#print axioms sequence
#print axioms splitAt
#print axioms exactRun
#print axioms uniqueView
#print axioms exactPrefix
#print axioms outerRollback
#print axioms keepAll
#print axioms dropPrefix
#print axioms dropOnFailure

end Ghost.ValueFlow
