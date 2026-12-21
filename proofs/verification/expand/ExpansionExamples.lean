import ExpansionPadding

namespace Ghost.Expand
open Ghost.Hint

def boundary (extra : Bool) : Row := fun i =>
  if 13 ≤ i ∧ i ≤ 23 then 1 else if i = 0 ∧ extra then 1 else 0

theorem largest : value (readAt (boundary false) 0) = cutoff-1 := by decide

theorem firstExcluded : value (readAt (boundary true) 0) = cutoff := by decide

theorem unusedHigh : packed (boundary true) 0 24 = cutoff + 8388608 := by decide

theorem finalSlot : complete 255 = 0 ∧ complete 256 = 1 := by decide

theorem finalProgress : index padding 8 = 0 ∧ flag padding 8 = 1 :=
  padProgress (Nat.le_refl 8)

theorem laneCount : rowCount * 3 = 105 ∧ rowCount * 8 - capacity = 24 := by decide

end Ghost.Expand

#print axioms Ghost.Expand.largest
#print axioms Ghost.Expand.firstExcluded
#print axioms Ghost.Expand.unusedHigh
#print axioms Ghost.Expand.finalSlot
#print axioms Ghost.Expand.finalProgress
#print axioms Ghost.Expand.laneCount
