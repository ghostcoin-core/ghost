import ObservedPayment

namespace Ghost.CoinAdmission

theorem compiledDecisions : observations.length = 66 ∧
    ∀ i, i < 66 → observations[i]? = some (Fixture.expect i) := by
  rw [observedEach]
  refine ⟨by simp,?_⟩
  intro i valid
  simp [valid]

theorem compiledAmounts :
    constructed = [0,1,2^96-2,2^96-1,2^96,2^96+1,2^128-1].map
      (fun n : Nat => (n,(checkedAmount n).map field)) := by decide

#print axioms compiledDecisions
#print axioms compiledAmounts
end Ghost.CoinAdmission
