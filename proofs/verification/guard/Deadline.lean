import Cancel

namespace Ghost.Guard

/-- A wrapping deadline must fail the program's comparison against the
original counter. Addition is on 256-bit EVM words. -/
theorem floorExact {opened hold now : Nat} (small : hold < wrap) :
    (opened ≤ (hold + opened) % wrap ∧ (hold + opened) % wrap ≤ now) ↔
    opened + hold < wrap ∧ opened + hold ≤ now := by
  by_cases valid : hold + opened < wrap
  · rw [Nat.mod_eq_of_lt valid]
    omega
  · have l : wrap ≤ hold + opened := by omega
    have h := Nat.mod_le (hold + opened - wrap) wrap
    rw [Nat.mod_eq_sub_mod l]
    omega

def ready (w : World) : Prop :=
  height w + 8640 < wrap ∧ height w + 8640 ≤ w.number ∧
  openedAt w + 259200 < wrap ∧ openedAt w + 259200 ≤ w.timestamp

theorem releaseExact (w : World) (t : State) :
    walk w (releaseEntry w) releaseSteps = some t ↔
      w.accept (slotMessage w) = true ∧ ready w ∧ instr w < 2^160 ∧
      w.accept (payMessage w) = true ∧ paid w = t := by
  rw [releasePath]
  unfold ready deadlineH deadlineT
  have h := floorExact (opened := height w) (now := w.number) (by decide : 8640 < wrap)
  have k := floorExact (opened := openedAt w) (now := w.timestamp) (by decide : 259200 < wrap)
  grind

theorem floorsInWords (w : World) (h : w.number < 2^64) (t : w.timestamp < 2^64) :
    ready w ↔ height w + 8640 ≤ w.number ∧ openedAt w + 259200 ≤ w.timestamp := by
  have width : 2^64 < wrap := by decide
  unfold ready
  omega

end Ghost.Guard

#print axioms Ghost.Guard.floorExact
#print axioms Ghost.Guard.releaseExact
#print axioms Ghost.Guard.floorsInWords
