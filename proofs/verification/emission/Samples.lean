import MachineReward
import Observed

namespace Ghost.Emission

def tailHeight : Profile → Nat
  | .fast => Observed.fastTail
  | .slow => Observed.slowTail

def samples (p : Profile) : List (Nat × Nat) :=
  match p with
  | .fast => Observed.fastRows
  | .slow => Observed.slowRows

set_option exponentiation.threshold 384 in
set_option maxHeartbeats 1600000 in
theorem recorded (p : Profile) :
    (samples p).length = 24 ∧
    (samples p).all (fun (h, n) => reward p h == n) = true := by
  cases p <;> decide

theorem tailPair (p : Profile) :
    1 < tailHeight p ∧ floorReward p < reward p (tailHeight p - 1) ∧
    reward p (tailHeight p) = floorReward p := by
  cases p <;> decide

theorem exactFloor (p : Profile) {h : Nat} (positive : 0 < h) :
    reward p h = floorReward p ↔ tailHeight p ≤ h := by
  obtain ⟨gt, before, atHeight⟩ := tailPair p
  constructor
  · intro floor
    apply Classical.byContradiction
    intro tooSmall
    have order := noIncrease p positive (by omega : h ≤ tailHeight p - 1)
    omega
  · intro after
    have order := noIncrease p (by omega : 0 < tailHeight p) after
    have low := (interval p (h-1)).1
    rw [reward, if_neg (by omega)] at order ⊢
    omega

end Ghost.Emission

#print axioms Ghost.Emission.recorded
#print axioms Ghost.Emission.tailPair
#print axioms Ghost.Emission.exactFloor
