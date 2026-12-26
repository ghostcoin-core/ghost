import CallbackRows

namespace Ghost.HistoryCallback

theorem observedCoverage :
    trials.map Trial.actual =
    [⟨.missing,1⟩,⟨.missing,1⟩,⟨.logs [],1⟩,
     ⟨.wrong 0 1,2⟩,⟨.wrong 0 2,2⟩,⟨.wrong 1 2,2⟩,⟨.wrong 2 1,2⟩,
     ⟨.logs [],2⟩,⟨.logs [.coin,.data],2⟩,
     ⟨.logs [.coin,.coinMarkers,.dataMarkers],2⟩,
     ⟨.logs [.coin,.data,.coin,.coinMarkers,.dataMarkers],2⟩,
     ⟨.invalid ⟨1,some 2⟩,2⟩,⟨.wrong 0 2,2⟩,⟨.wrong 0 2,2⟩] := by
  decide +kernel

theorem callbackDifferential : trials.map runTrial = trials.map Trial.actual := by
  decide +kernel

#print axioms observedCoverage
#print axioms callbackDifferential

end Ghost.HistoryCallback
