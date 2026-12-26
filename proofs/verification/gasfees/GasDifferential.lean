import GasObserved

namespace Ghost.GasFees

theorem compiledReports :
    observed.length = 25 ∧ ∀ row ∈ observed, predict row.1 = row.2 := by decide

-- A transaction rejected after prepayment is distinguished from a CALL
-- failure with a receipt. The observed refund counter is taken at exit.
theorem observedInputs :
    ∀ row ∈ observed, row.1.pool < 2^64 ∧ row.1.funds + 48 < 2^256 ∧
      (row.2.receipt = true → row.1.usage.left + row.1.intrinsic ≤ row.1.offer.limit) ∧
      (row.1.halt ≠ .success → row.1.usage.counter = 0) ∧
      (row.1.halt = .exceptional → row.1.usage.left = 0) := by decide

end Ghost.GasFees

#print axioms Ghost.GasFees.compiledReports
#print axioms Ghost.GasFees.observedInputs
