import TailRows

namespace Ghost.TailRead

theorem choicesCoverage :
    choices.map Choice.size = [1,3,2,2,2,2,2,2,2,1,2,1] := by
  decide +kernel

theorem runsDifferential :
    choices.map (fun row => runSize row.first row.rest) = choices.map Choice.size := by
  decide +kernel

theorem trialCoverage :
    trials.length = 22 ∧ trials.map (fun row => row.observed.status) =
      [.success,.success,.closed,.success,.success,.success,
       .success,.missing,.short,.height,.failure,.failure,.height,
       .height,.failure,.success,.short,.height,.failure,.success,.success,.missing] := by
  decide +kernel

theorem readsDifferential : trials.map runTrial = trials.map Trial.observed := by
  decide +kernel

#print axioms choicesCoverage
#print axioms runsDifferential
#print axioms trialCoverage
#print axioms readsDifferential

end Ghost.TailRead
