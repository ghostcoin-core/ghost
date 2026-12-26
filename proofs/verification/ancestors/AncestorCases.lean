import AncestorRows

namespace Ghost.Ancestors

theorem observedRecovery :
    (trials.take 12).all (fun r => r.1.sideIndex.isNone) = true ∧
    (trials.take 12).map (fun r => execute r.1) =
      (trials.take 12).map (fun r => some r.2) := by decide

theorem observedSide :
    trials.length = 31 ∧ (trials.drop 12).all (fun r => r.1.sideIndex.isSome) = true ∧
    (trials.drop 12).map (fun r => execute r.1) =
      (trials.drop 12).map (fun r => some r.2) := by decide

end Ghost.Ancestors

#print axioms Ghost.Ancestors.observedRecovery
#print axioms Ghost.Ancestors.observedSide
