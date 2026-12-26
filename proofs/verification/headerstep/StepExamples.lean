import ObservedStep

namespace Ghost.HeaderStep

#guard samples.all replay
#guard rawSamples.all rawReplay

theorem case_counts : samples.length = 50 ∧ rawSamples.length = 12 := by decide

theorem key_counts :
    calls.take 13 = [(0,0),(1,1),(1,2),(1,3),(1,4),(1,7),(1,8),(2,9),(3,10),(3,11),
      (3,16),(3,17),(5,25)] := by decide

set_option maxHeartbeats 4000000 in
theorem batch_replay : ([0,2,6,7,13,17,26,28,29,43,46].all (fun i =>
    (samples[i]?.map replay).getD false)) = true := by decide

set_option maxHeartbeats 3000000 in
theorem parser_replay : (rawSamples.take 3).all rawReplay = true := by decide

#print axioms case_counts
#print axioms key_counts
#print axioms batch_replay
#print axioms parser_replay

end Ghost.HeaderStep
