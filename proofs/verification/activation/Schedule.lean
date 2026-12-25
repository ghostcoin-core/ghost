import ActivationRows

namespace Ghost.Activation

theorem startUnset (special : Bool) (stop h : Option Nat) :
    blockOn special stop none h = false ∧ timeOn none h = false := by
  cases h <;> exact ⟨rfl, rfl⟩

theorem missingHead (special : Bool) (stop start : Option Nat) :
    blockOn special stop start none = false ∧ timeOn start none = false := by
  cases start <;> exact ⟨rfl, rfl⟩

-- The node converts block thresholds to signed 64-bit integers. State
-- the usable range explicitly, including for the deactivation threshold.
theorem blockBoundary {start : Nat} (fits : start < 2^63) (h : Nat) (stop : Option Nat) :
    blockOn false stop (some start) (some h) = true ↔ start ≤ h := by
  simp [blockOn, signed, fits]

theorem blockWindow {start stop : Nat} (a : start < 2^63) (b : stop < 2^63) (h : Nat) :
    blockOn true (some stop) (some start) (some h) = true ↔ start ≤ h ∧ h < stop := by
  simp [blockOn, signed, a, b]
  omega

theorem ordinaryPersists {start h k : Nat} (a : start < 2^63) (le : h ≤ k)
    (on : blockOn false none (some start) (some h) = true) :
    blockOn false none (some start) (some k) = true :=
  (blockBoundary a k none).2 (Nat.le_trans ((blockBoundary a h none).1 on) le)

theorem firstActive {start h : Nat} (a : start < 2^63)
    (before : blockOn false none (some start) (some h) = false)
    (after : blockOn false none (some start) (some (h+1)) = true) :
    start = h + 1 := by
  have late := (blockBoundary a (h+1) none).1 after
  have early : ¬start ≤ h := fun e => by
    have := (blockBoundary a h none).2 e
    simp [before] at this
  omega

theorem timeBoundary (start now : Nat) :
    timeOn (some start) (some now) = true ↔ start ≤ now := by simp [timeOn]

theorem sunsetBoundary (start h : Nat) :
    rescueOff (some start) h = true ↔ start ≤ h := by simp [rescueOff]

theorem sunsetUnset (h : Nat) : rescueOff none h = false := rfl

theorem clocksAgree {start : Nat} (a : start < 2^63) (h : Nat) :
    blockOn false none (some start) (some h) = rescueOff (some start) h ∧
    timeOn (some start) (some h) = rescueOff (some start) h := by
  simp [timeOn, blockOn, signed, a, rescueOff]

-- A rule absent in an older client is indistinguishable up to (and
-- excluding) its scheduled activation height. No operator adoption premise.
theorem upgradePrefix {start : Nat} (a : start < 2^63) (h : Nat) :
    blockOn false none none (some h) = blockOn false none (some start) (some h) ↔
      h < start := by
  simp [blockOn, signed, a]

theorem scheduleAgreement {a b : Nat} (aFits : a < 2^63) (bFits : b < 2^63) :
    (∀ h, blockOn false none (some a) (some h) =
      blockOn false none (some b) (some h)) ↔ a = b := by
  constructor
  · intro eq
    have aa := (blockBoundary aFits a none).2 (Nat.le_refl _)
    have bb := (blockBoundary bFits b none).2 (Nat.le_refl _)
    rw [eq a] at aa
    rw [← eq b] at bb
    exact Nat.le_antisymm ((blockBoundary aFits b none).1 bb) ((blockBoundary bFits a none).1 aa)
  · rintro rfl h
    rfl

end Ghost.Activation

#print axioms Ghost.Activation.startUnset
#print axioms Ghost.Activation.missingHead
#print axioms Ghost.Activation.blockBoundary
#print axioms Ghost.Activation.blockWindow
#print axioms Ghost.Activation.ordinaryPersists
#print axioms Ghost.Activation.firstActive
#print axioms Ghost.Activation.timeBoundary
#print axioms Ghost.Activation.sunsetBoundary
#print axioms Ghost.Activation.sunsetUnset
#print axioms Ghost.Activation.clocksAgree
#print axioms Ghost.Activation.upgradePrefix
#print axioms Ghost.Activation.scheduleAgreement
