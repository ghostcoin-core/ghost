import Schedule

namespace Ghost.Activation

abbrev Row := String × Bool × Option Nat × List Bool

def samples : List (Option Nat) :=
  [none, some 0, some 1, some (2^63-1), some (2^63), some (2^64-1)]

-- The special transition and its deactivation are both unset on the
-- public test network. The window itself is checked separately below.
def enabled (r : Row) (height time : Option Nat) : Bool :=
  if r.2.1 then timeOn r.2.2.1 time
  else blockOn (r.1 == "GetECBP1100Transition") none r.2.2.1 height

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem compiledSchedule :
    schedule.length = 81 ∧
    (schedule.filter fun r => r.2.1).length = 12 ∧
    (schedule.filter fun r => r.2.2.1.isSome).length = 44 ∧
    schedule.all (fun r => r.2.2.2 == samples.map (fun n => enabled r n n)) = true := by
  decide

theorem differential :
    boundaries.length = 48 ∧ boundaries.all (fun (start, clock, n, on, window, timed, rescue) =>
      blockOn false none start (some n) == on &&
      blockOn true (some 15) start (some n) == window &&
      timeOn clock (some n) == timed && rescueOff clock n == rescue) = true := by
  decide

def initialOnly (r : Row) : Bool :=
  r.2.2.1 == none || (r.2.1 == false && r.2.2.1 == some 0)

theorem scheduleShape : schedule.all initialOnly = true := by decide

theorem noDelayedSwitch {r : Row} (mem : r ∈ schedule) (height time : Nat) :
    enabled r (some height) (some time) = r.2.2.1.isSome := by
  have spec := List.all_eq_true.mp scheduleShape r mem
  rcases r with ⟨name, clock, start, results⟩
  cases start with
  | none => simp [enabled, timeOn, blockOn]
  | some n =>
    simp [initialOnly] at spec
    obtain ⟨rfl, rfl⟩ := spec
    simp [enabled, blockOn, signed]

theorem replayStable {r : Row} (mem : r ∈ schedule) (h₁ t₁ h₂ t₂ : Nat) :
    enabled r (some h₁) (some t₁) = enabled r (some h₂) (some t₂) := by
  rw [noDelayedSwitch mem, noDelayedSwitch mem]

-- Each forbidden height and time getter in the profile is present,
-- and every occurrence of it in the compiled table is unset.
def covered (name : String) : Bool :=
  schedule.any (fun r => r.1 == name) &&
  schedule.all (fun r => r.1 != name || r.2.2.1.isNone)

theorem profileCoverage : excluded.length = 13 ∧ excluded.all covered = true := by decide

theorem forbiddenNeverEnabled {r : Row} (mem : r ∈ schedule) (off : r.1 ∈ excluded)
    (height time : Nat) : enabled r (some height) (some time) = false := by
  have h := List.all_eq_true.mp profileCoverage.2 r.1 off
  simp only [covered, Bool.and_eq_true] at h
  have p := List.all_eq_true.mp h.2 r mem
  simp at p
  rw [noDelayedSwitch mem, p]
  rfl

end Ghost.Activation

#print axioms Ghost.Activation.compiledSchedule
#print axioms Ghost.Activation.differential
#print axioms Ghost.Activation.scheduleShape
#print axioms Ghost.Activation.noDelayedSwitch
#print axioms Ghost.Activation.replayStable
#print axioms Ghost.Activation.profileCoverage
#print axioms Ghost.Activation.forbiddenNeverEnabled
