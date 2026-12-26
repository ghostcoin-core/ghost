import IntrinsicObserved

namespace Ghost.Intrinsic

theorem compiledRows : observed.length = 25 ∧
    ∀ row ∈ observed, predict row.1 = some row.2 := by decide

theorem compiledInputs : ∀ row ∈ observed,
    let t := row.1
    payload t.fields ≤ t.envelopeBytes ∧ t.envelopeBytes ≤ accountLimit ∧
    t.fields.nz ≤ t.fields.bytes ∧ Ghost.GasFees.gate t.bid funds pool = .ok := by decide

theorem compiledDomain : ∀ row ∈ observed, Sized row.1.fields ∧
    Ghost.GasFees.Eligible row.1.bid funds pool := by
  intro row mem
  obtain ⟨cover, upper, nz, accepted⟩ := compiledInputs row mem
  exact ⟨envelope nz cover (Nat.le_trans upper schedule.2.2.2.1),
    Ghost.GasFees.accepted.mp accepted⟩

theorem compiledWords : observedSizes.length = 12 ∧
    ∀ row ∈ observedSizes, row.1 ≤ top ∧ wordSize row.1 = row.2 := by decide

theorem compiledTariff : observedSchemes.length = 7 ∧
    ∀ row ∈ observedSchemes, extra .account row.1 = row.2.1 ∧
    extra .binding row.1 = row.2.2 := by decide

theorem compiledExtras : observedExtras.length = 12 ∧
    ∀ row ∈ observedExtras, row.2.1 ≤ top ∧
    projected row.1 ⟨0,0,0,0⟩ row.2.1 = row.2.2 := by decide

end Ghost.Intrinsic

#print axioms Ghost.Intrinsic.compiledRows
#print axioms Ghost.Intrinsic.compiledInputs
#print axioms Ghost.Intrinsic.compiledDomain
#print axioms Ghost.Intrinsic.compiledWords
#print axioms Ghost.Intrinsic.compiledTariff
#print axioms Ghost.Intrinsic.compiledExtras
