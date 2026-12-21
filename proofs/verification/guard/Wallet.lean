import Closure

namespace Ghost.Guard

/-- Wallet checked addition on the two unsigned 64-bit clocks. The
release call builder also checks the slot, destination and policy. -/
def checkedFloor (opened delay now : Nat) : Prop :=
  opened + delay < 2^64 ∧ opened + delay ≤ now

theorem walletFloor (w : World) (h : w.number < 2^64) (t : w.timestamp < 2^64) :
    ready w ↔ checkedFloor (height w) 8640 w.number ∧
      checkedFloor (openedAt w) 259200 w.timestamp := by
  rw [floorsInWords w h t]
  unfold checkedFloor
  omega

theorem cannotTruncate (w : World) (h : w.number < 2^64) (t : w.timestamp < 2^64)
    (overflow : 2^64 ≤ height w + 8640 ∨ 2^64 ≤ openedAt w + 259200) :
    run w ≠ some (paid w) := by
  intro success
  have := bothFloors success
  omega

theorem blocksAlone (w : World) (early : w.timestamp < openedAt w + 259200) :
    run w ≠ some (paid w) := fun ok => Nat.not_le_of_lt early (bothFloors ok).2.1

theorem secondsAlone (w : World) (early : w.number < height w + 8640) :
    run w ≠ some (paid w) := fun ok => Nat.not_le_of_lt early (bothFloors ok).1

theorem noDirtyDestination (w : World) (dirty : 2^160 ≤ instr w) :
    run w ≠ some (paid w) := fun ok => Nat.not_le_of_lt (bothFloors ok).2.2 dirty

theorem noExtraBytes {w : World} {t : State} (ok : run w = some t) :
    w.size = 36 ∨ w.size = 516 := by
  rcases (exactlyTwoPaths w t).mp ok with ⟨h, _⟩ | ⟨h, _⟩
  · exact .inl h.1.symm
  · exact .inr h.1.symm

end Ghost.Guard

#print axioms Ghost.Guard.walletFloor
#print axioms Ghost.Guard.cannotTruncate
#print axioms Ghost.Guard.blocksAlone
#print axioms Ghost.Guard.secondsAlone
#print axioms Ghost.Guard.noDirtyDestination
#print axioms Ghost.Guard.noExtraBytes
