import CoinFixtures

namespace Ghost.CoinRecovery
open Fixtures

set_option maxHeartbeats 4000000 in
theorem compiledScans : Observed.scans.length = 51 ∧ scansMatch = true := by decide

set_option maxHeartbeats 4000000 in
theorem compiledRefreshes : Observed.refreshes.length = 25 ∧ updatesMatch = true := by decide

theorem compiledRollover : runRollover = Observed.rollover := by decide

theorem compiledChoices : Observed.choices.length = 72 ∧ choicesMatch = true := by decide

end Ghost.CoinRecovery

#print axioms Ghost.CoinRecovery.compiledScans
#print axioms Ghost.CoinRecovery.compiledRefreshes
#print axioms Ghost.CoinRecovery.compiledRollover
#print axioms Ghost.CoinRecovery.compiledChoices
