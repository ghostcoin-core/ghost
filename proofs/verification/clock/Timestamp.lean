import Schedule

namespace Ghost.Clock

def wordMax : Nat := 2^64 - 1

inductive Check where
  | accept | overflow | notLater | future
  deriving DecidableEq, Repr

-- Subtraction occurs only after the lower-bound comparison.
def nodeTime (parent time now : Nat) : Check :=
  if time ≥ cutoff then .overflow
  else if time ≤ parent then .notLater
  else if time > drift ∧ time - drift > now then .future
  else .accept

def clientTime (parent time now : Nat) : Prop :=
  parent < time ∧ time < cutoff ∧ time ≤ min wordMax (now + drift)

def inRange (parent time now : Nat) : Prop :=
  parent < time ∧ time < cutoff ∧ time ≤ now + drift

theorem driftCheck (time now : Nat) :
    time > drift ∧ time - drift > now ↔ time > now + drift := by omega

theorem guardedSub {time : Nat} (large : time > drift) (ok : time ≤ wordMax) :
    time - drift + drift = time ∧ time - drift ≤ wordMax := by omega

theorem exactTime (parent time now : Nat) :
    nodeTime parent time now = .accept ↔ inRange parent time now := by
  unfold nodeTime inRange
  split
  · simp; omega
  split
  · simp; omega
  split <;> simp <;> omega

theorem clientsAgree (parent time now : Nat) :
    nodeTime parent time now = .accept ↔ clientTime parent time now := by
  have limit : cutoff ≤ wordMax := by decide
  rw [exactTime]
  unfold inRange clientTime
  omega

theorem advancingClock {p t n n' : Nat} (ok : nodeTime p t n = .accept) (move : n ≤ n') :
    nodeTime p t n' = .accept := by
  rw [exactTime] at ok ⊢
  unfold inRange at *
  omega

theorem increasing {p t n : Nat} (ok : nodeTime p t n = .accept) :
    p + 1 ≤ t ∧ p < cutoff - 1 ∧ t ≤ n + drift := by
  rw [exactTime] at ok
  unfold inRange at ok
  omega

theorem admitsNext (p n : Nat) :
    (∃ t, nodeTime p t n = .accept) ↔ p + 1 < cutoff ∧ p < n + drift := by
  constructor
  · rintro ⟨t,h⟩
    have := increasing h
    omega
  · intro h
    refine ⟨p+1,(exactTime _ _ _).mpr ?_⟩
    unfold inRange
    omega

inductive Extension (anchor : Nat) : Nat → Nat → Prop
  | base : Extension anchor 0 anchor
  | step {n parent time now} : Extension anchor n parent →
      nodeTime parent time now = .accept → Extension anchor (n+1) time

theorem strictHistory {anchor n time : Nat} (hist : Extension anchor n time) :
    anchor + n ≤ time ∧ (n = 0 ∨ time < cutoff) := by
  induction hist with
  | base => exact ⟨Nat.le_refl _, Or.inl rfl⟩
  | step _ ok ih =>
    have h := (exactTime _ _ _).mp ok
    unfold inRange at h
    omega

theorem heightFits {anchor n time : Nat} (hist : Extension anchor n time) :
    n < cutoff ∧ n + 1 ≤ wordMax := by
  have h := strictHistory hist
  have lt : 0 < cutoff ∧ cutoff < wordMax := by decide
  omega

end Ghost.Clock

#print axioms Ghost.Clock.driftCheck
#print axioms Ghost.Clock.guardedSub
#print axioms Ghost.Clock.exactTime
#print axioms Ghost.Clock.clientsAgree
#print axioms Ghost.Clock.advancingClock
#print axioms Ghost.Clock.increasing
#print axioms Ghost.Clock.admitsNext
#print axioms Ghost.Clock.strictHistory
#print axioms Ghost.Clock.heightFits
