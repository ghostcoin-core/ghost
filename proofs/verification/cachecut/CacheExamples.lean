import ObservedCache

namespace Ghost.CacheCut

set_option maxHeartbeats 3000000 in
theorem replayExact : probes.length = 14 ∧ probes.all replay = true := by decide

#print axioms replayExact

end Ghost.CacheCut
