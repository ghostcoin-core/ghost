import WorkThreshold

namespace Ghost.Witness

variable {x : Window}

def tick (x : Window) (delay : Nat) : Window := {x with clock := x.clock+delay}

theorem rising (x : Window) (delay : Nat) : minimum x ≤ minimum (tick x delay) := by
  have n : periods x ≤ periods (tick x delay) := by
    unfold periods tick drift blockTime
    simp only
    omega
  have p : due x ≤ due (tick x delay) := Nat.mul_le_mul_right x.difficulty n
  unfold minimum
  omega

theorem elapsedGuard (x : Window) (delay : Nat) (ok : checkTipWork x = true) :
    checkTipWork (tick x delay) = true ↔
      x.clock+delay ≤ x.start+30720 ∧ x.clock+delay ≤ x.tip+600 ∧
        x.saved + minimum (tick x delay) ≤ x.total := by
  have good := ((accept _).mp ok).1
  rw [accept]
  unfold Timely at good ⊢
  change (_ ∧ _ ∧ _ ∧ _) ∧ x.saved + minimum (tick x delay) ≤ x.total ↔ _
  simp only [tick]
  omega

theorem cannotRecover (x : Window) (delay wait : Nat)
    (seen : checkTipWork x = true) (expired : checkTipWork (tick x delay) = false) :
    checkTipWork (tick x (delay+wait)) = false := by
  apply Bool.eq_false_iff.mpr
  intro ready
  rw [elapsedGuard x _ seen] at ready
  have le : minimum (tick x delay) ≤ minimum (tick x (delay+wait)) := by
    rw [show tick x (delay+wait) = tick (tick x delay) wait by simp [tick,Nat.add_assoc]]
    exact rising _ _
  have valid : checkTipWork (tick x delay) = true :=
    (elapsedGuard x delay seen).mpr (by omega)
  simp [expired] at valid

theorem shiftWork (x : Window) (past : Nat) :
    checkTipWork {x with saved := past+x.saved,total := past+x.total} = checkTipWork x := by
  rw [Bool.eq_iff_iff,accept,accept]
  simp [minimum,due,periods,Timely,Nat.add_assoc]

theorem shiftClock (x : Window) (past : Nat) :
    checkTipWork {x with start := past+x.start,tip := past+x.tip,clock := past+x.clock} =
      checkTipWork x := by
  rw [Bool.eq_iff_iff,accept,accept]
  simp [minimum,due,periods,Timely,Nat.add_assoc,Nat.add_sub_add_left]

end Ghost.Witness

#print axioms Ghost.Witness.rising
#print axioms Ghost.Witness.elapsedGuard
#print axioms Ghost.Witness.cannotRecover
#print axioms Ghost.Witness.shiftWork
#print axioms Ghost.Witness.shiftClock
