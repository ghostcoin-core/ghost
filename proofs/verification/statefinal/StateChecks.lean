import StateObserved

namespace Ghost.StateFinal

theorem stepCount : observed.rows.length = 26 := by decide
theorem diskTrie : testTrial .trie observed = true := by decide
theorem diskSnapshot : testTrial .snapshot observed = true := by decide
theorem diskFallback : testTrial .fallback observed = true := by decide

end Ghost.StateFinal

#print axioms Ghost.StateFinal.stepCount
#print axioms Ghost.StateFinal.diskTrie
#print axioms Ghost.StateFinal.diskSnapshot
#print axioms Ghost.StateFinal.diskFallback
