import StateExecuted

namespace Ghost.StateFinal

theorem signedCalls : probeCalls .trie callSeed observedCalls reopened = true := by decide

theorem signedCoverage :
    observedCalls.length = 6 ∧ (observedCalls.filter Call.reverted).length = 2 ∧
    observedCalls.foldl (fun n c => n + c.writes.length) 0 = 18 ∧
    reopened = (66000,66000,257,257) := by decide

end Ghost.StateFinal

#print axioms Ghost.StateFinal.signedCalls
#print axioms Ghost.StateFinal.signedCoverage
