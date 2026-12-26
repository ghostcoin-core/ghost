import CommitRows

namespace Ghost.PageCommit

theorem coverage :
    trials.length = 22 ∧
    trials.map (fun t => t.observed.count) =
      [0,0,0,8,0,8,8,0,0,0,4,4,4,4,4,0,8,8,8,8,8,7] ∧
    trials.map (fun t => t.observed.status) =
      List.replicate 9 .success ++
        [.closed,.success,.failure,.failure,.missing,.short,.success,.success,
         .missing,.success,.failure,.success,.success] := by
  decide +kernel

theorem differential : trials.map runTrial = trials.map Trial.observed := by
  decide +kernel

#print axioms coverage
#print axioms differential

end Ghost.PageCommit
