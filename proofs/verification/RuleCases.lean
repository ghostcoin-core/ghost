import RuleWitnesses

namespace Ghost.Rule

open Ghost.Opening

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem offCase : Gates plainCase.tr := by
  refine ⟨fun r _ c _ => sampleBounds _ (by decide) r c, fun _ _ _ a b => sampleBits _ a b,
    fun _ _ _ lo _ => sampleStable _ lo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bit
    decide +kernel
  all_goals decide +kernel

theorem onCase : Gates activeCase.tr := by
  refine ⟨fun r _ c _ => sampleBounds _ (by decide) r c, fun _ _ _ a b => sampleBits _ a b,
    fun _ _ _ lo _ => sampleStable _ lo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bit
    decide +kernel
  all_goals decide +kernel

theorem offReports : Evaluated plainCase.table plainCase.tr := by
  apply twoReports <;> decide +kernel

theorem onReports : Evaluated activeCase.table activeCase.tr := by
  apply twoReports <;> decide +kernel

theorem offPays : switch plainCase.tr = 0 ∧ effective plainCase.tr = fun _ => 0 :=
  ⟨by decide,plain offCase (by decide)⟩

theorem onPays : Authorized activeCase.table activeCase.tr (ruleBody activeCase.tr) := by
  have b : switch activeCase.tr = 1 := by decide
  exact ⟨b,rfl, enabledAuth onCase onReports b, requiredByte onCase b⟩

end Ghost.Rule

#print axioms Ghost.Rule.offCase
#print axioms Ghost.Rule.onCase
#print axioms Ghost.Rule.offReports
#print axioms Ghost.Rule.onReports
#print axioms Ghost.Rule.offPays
#print axioms Ghost.Rule.onPays
