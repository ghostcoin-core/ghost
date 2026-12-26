import MarkerRows

namespace Ghost.MarkerSearch

theorem trialCoverage :
    trials.length = 16 ∧ trials.map (fun t => t.actual.answer) =
      [some 1, some 3, some 4, some 8, some 2, none, some 3, some 3, some 8,
       some 8, some 4096, some 1025, none, none, some 2147483649, some 4294967296] := by
  decide +kernel

theorem readsDifferential : trials.map runTrial = trials.map Trial.actual := by
  decide +kernel

#print axioms trialCoverage
#print axioms readsDifferential

end Ghost.MarkerSearch
