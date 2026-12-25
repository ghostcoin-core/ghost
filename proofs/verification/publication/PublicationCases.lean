import PublicationRows

namespace Ghost.Publication

def observedCall (row : Observation) : Outcome :=
  if row.publicCall then WriteBlockAndSetHead row.acquired row.input
  else writeBlockAndSetHead row.input

def observedResult (row : Observation) :=
  let r := observedCall row
  (statusCode r.status, r.error,
    ((writes r.actions).getLast?.map (100 + ·)).getD row.input.current,
    evictions r.actions)

def expectedResult (row : Observation) :=
  (row.status, row.error, row.finalHead, if row.evicted then [row.input.hash] else [])

theorem allCalls :
    observations.length = 21 ∧
    observations.map Observation.status =
      [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1] := by
  decide +kernel

theorem resultsAgree :
    observations.map observedResult = observations.map expectedResult := by
  decide +kernel

theorem sendsAgree :
    observations.map (fun row => messages (observedCall row).actions) =
      observations.map Observation.sends := by
  decide +kernel

#print axioms allCalls
#print axioms resultsAgree
#print axioms sendsAgree

end Ghost.Publication
