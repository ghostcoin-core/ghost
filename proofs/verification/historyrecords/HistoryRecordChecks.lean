import HistoryRecordRows

namespace Ghost.HistoryRecords

theorem receiptCoverage :
    trials.length = 18 ∧
    (trials.map (fun t => t.actual.counts.length)).sum = 78 ∧
    trials.filterMap (fun t => match t.actual.status with
      | .ok _ => none
      | .failed p => some p) =
        [⟨0,none⟩,⟨2,none⟩,⟨0,some 0⟩,⟨1,some 2⟩,⟨1,some 1⟩,
         ⟨0,some 0⟩,⟨0,some 1⟩,⟨1,some 0⟩] := by
  decide +kernel

theorem receiptDifferential : trials.map runTrial = trials.map Trial.actual := by
  decide +kernel

#print axioms receiptCoverage
#print axioms receiptDifferential

end Ghost.HistoryRecords
