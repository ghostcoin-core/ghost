import StateWireData

namespace Ghost.StateFinal

theorem compiledBytes : observedBytes.length = 9 ∧ observedBytes.all wireCheck = true := by decide

theorem compiledOrigin :
    observedOrigin.length = 32 ∧ observedOrigin.all originCheck = true ∧
    observedOrigin.any (fun r => r.path && r.cleared && r.base == 257 &&
      r.first == some 0 && r.after == some 257) = true := by decide

end Ghost.StateFinal

#print axioms Ghost.StateFinal.compiledBytes
#print axioms Ghost.StateFinal.compiledOrigin
