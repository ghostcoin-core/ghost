import BindingEvents

namespace Ghost.BindingFlow.Sample

theorem single : matchesRows one = true := by decide +kernel
theorem pair : matchesRows two = true := by decide +kernel
theorem interleaved : matchesRows six = true := by decide +kernel
theorem repeated : matchesRows nine = true := by decide +kernel

theorem pairedBlock : Agrees two := agreement pair

theorem everyObservation :
    ∀ x ∈ [one,two,six,nine], Agrees x := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl | rfl | rfl | rfl)
  · exact agreement single
  · exact pairedBlock
  · exact agreement interleaved
  · exact agreement repeated

#print axioms single
#print axioms pair
#print axioms interleaved
#print axioms repeated
#print axioms pairedBlock
#print axioms everyObservation

end Ghost.BindingFlow.Sample
