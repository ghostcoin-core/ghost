import ObservedHeader

namespace Ghost.HeaderParse

-- Compare every header in the evaluator. Recheck representative complete
-- successes, failures and the prefix corpus independently in the kernel.
#guard rawCases.all headerAgrees

theorem header_count : rawCases.length = 97 := by decide

set_option maxHeartbeats 3000000 in
theorem prefix_replay : prefixes.length = 30 ∧ prefixes.all prefixAgrees = true := by decide

set_option maxHeartbeats 4000000 in
theorem header_replay : (rawCases.take 2).all headerAgrees = true := by decide

#print axioms header_count
#print axioms prefix_replay
#print axioms header_replay

end Ghost.HeaderParse
