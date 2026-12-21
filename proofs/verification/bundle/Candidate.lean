import Packing

namespace Ghost.Bundle

/-- The gas pool and state snapshot of ApplyGhostBundleForPacking. -/
structure Candidate (σ : Type) where
  state : σ
  room : Nat
  used : Nat

variable {σ : Type}

def tryPack (c : Candidate σ) (checked : Bool) (beta : Nat) (xs : Trace σ) :
    Option (Candidate σ) :=
  let gas := reserve xs.length
  if c.room < gas then none
  else if !checked then none
  else match decideBundle true beta c.state xs with
    | .keep t => some ⟨t, c.room - gas, c.used + gas⟩
    | _ => none

/-- On failure the caller has the same state, logs, gas pool and used gas
counter. State includes the log journal and any other reversible effects. -/
def afterAttempt (c : Candidate σ) (checked : Bool) (beta : Nat) (xs : Trace σ) :=
  (tryPack c checked beta xs).getD c

variable {c d : Candidate σ} {xs : Trace σ} {checked : Bool} {beta : Nat}

theorem refuseEarly (h : c.room < reserve xs.length ∨ checked = false) :
    afterAttempt c checked beta xs = c := by
  rcases h with low | no
  · simp [afterAttempt, tryPack, low]
  · simp [afterAttempt, tryPack, no]

theorem failureRestores (bad : ∀ t, decideBundle true beta c.state xs ≠ .keep t) :
    afterAttempt c checked beta xs = c := by
  unfold afterAttempt tryPack
  cases dec : decideBundle true beta c.state xs <;> simp
  exact False.elim (bad _ dec)

theorem revertStructural (bad : ¬ harmless xs) :
    afterAttempt c checked beta xs = c :=
  failureRestores fun _ => by simp [invalidRollback bad]

theorem revertSkipped (ok : harmless xs) (unpaid : payments xs = []) :
    afterAttempt c checked beta xs = c :=
  failureRestores fun _ => by simp [noPayer ok unpaid]

theorem revertShort (low : burned beta (payments xs) < beta * reserve xs.length) :
    afterAttempt c checked beta xs = c :=
  failureRestores fun _ kept =>
    Nat.not_le_of_lt low ((retainedIff.mp kept).2.2.1 rfl)

theorem acceptedState (ok : tryPack c checked beta xs = some d) :
    checked = true ∧ reserve xs.length ≤ c.room ∧
    decideBundle true beta c.state xs = .keep d.state ∧
    d.room + reserve xs.length = c.room ∧ d.used = c.used + reserve xs.length := by
  unfold tryPack at ok
  dsimp at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · split at ok <;> first | contradiction | skip
      cases ok
      simp_all

theorem exactGas (ok : tryPack c checked beta xs = some d)
    (cap : c.room + c.used ≤ blockLimit) :
    d.room + d.used = c.room + c.used ∧ d.used ≤ blockLimit ∧
    d.used < 2^64 ∧ xs.length ≤ 31 ∧ xs.length ≤ capacity c.room := by
  obtain ⟨_, fits, _, r, u⟩ := acceptedState ok
  have n := blockMaximum (by omega : c.room ≤ blockLimit) fits
  have no : blockLimit < 2^64 := by decide
  have declared : 31 ≤ wireLimit := by decide
  have count := (gasCapacity c.room xs.length).mpr ⟨Nat.le_trans n declared, fits⟩
  omega

theorem committedReceipt (ok : tryPack c checked beta xs = some d)
    (valid : validPayments beta (payments xs)) :
    d.state = retained c.state (payments xs) ∧
    amounts (payments xs) = burned beta (payments xs) + tips beta (payments xs) ∧
    beta * (d.used - c.used) ≤ burned beta (payments xs) ∧
    0 < (payments xs).length := by
  obtain ⟨_, _, keep, _, u⟩ := acceptedState ok
  obtain ⟨n, _, split, b, eff⟩ := acceptedCoverage keep valid
  rw [u, Nat.add_sub_cancel_left]
  exact ⟨eff, split, b, n⟩

end Ghost.Bundle

#print axioms Ghost.Bundle.refuseEarly
#print axioms Ghost.Bundle.failureRestores
#print axioms Ghost.Bundle.revertStructural
#print axioms Ghost.Bundle.revertSkipped
#print axioms Ghost.Bundle.revertShort
#print axioms Ghost.Bundle.acceptedState
#print axioms Ghost.Bundle.exactGas
#print axioms Ghost.Bundle.committedReceipt
