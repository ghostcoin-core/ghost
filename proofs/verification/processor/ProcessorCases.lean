import ProcessorRows

namespace Ghost.Processor

theorem observationsMatch :
    observed.length = 26 ∧ observed.map replay = observed.map Row.result := by
  decide

-- Synthetic successful handler observations for every supported route.
-- The two equal bindings preserve multiplicity. Even if the public root
-- receipt carries a log, Process omits it from its block-level list.
def allRoutes : List Tx := [
  { kind := 0x50, receipt := 1, logs := [1, 2] },
  { kind := 0x51, receipt := 2 },
  { kind := 0x52, receipt := 3, logs := [3] },
  { kind := 0x56, receipt := 4, logs := [4], claimed := [8, 8] },
  { kind := 0x57, receipt := 5, atRoot := 8, current := 8 },
  { kind := 0x53, receipt := 6 },
  { kind := 0x54, receipt := 7, logs := [5] },
  { kind := 0x55, receipt := 8, logs := [6] },
  { kind := 0x57, receipt := 9, atRoot := 8, current := 8, logs := [7], gasAfter := 42 }]

theorem everyRouteInOrder :
    process { withdrawals := 1, byHeight := true } allRoutes = {
      out := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 2, 3, 5, 6, 7], 42⟩
      checks := List.range 9
      contexts := List.range 9
      handlers := [.reveal, .reveal, .accountMsg, .publicRoot, .binding,
                   .reveal, .policyAction, .bundle, .binding]
      finalized := 1 } := by decide

end Ghost.Processor

#print axioms Ghost.Processor.observationsMatch
#print axioms Ghost.Processor.everyRouteInOrder
