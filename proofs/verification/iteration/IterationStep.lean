import IterationLayout

namespace Ghost.Iteration
variable {α ε : Type}

-- validate may be any body validator. The three cases distinguish
-- invocation from its return value, including a clean header and bad body.
theorem stepPasses (validate : α → Option ε) (block : α) (header : Option ε) :
    (step validate block header).error = none ↔
      header = none ∧ validate block = none := by
  cases header <;> simp [step]

theorem bodyCalledIff (validate : α → Option ε) (block : α) (header : Option ε) :
    (step validate block header).bodyCalled = true ↔ header = none := by
  cases header <;> simp [step]

theorem headerFailure (validate : α → Option ε) (block : α) (err : ε) :
    step validate block (some err) = ⟨some err, false⟩ := rfl

theorem cleanHeader (validate : α → Option ε) (block : α) :
    step validate block none = ⟨validate block, true⟩ := rfl

theorem peekOnlyHeader (header : Option ε) :
    inspectHeader header = ⟨header, false⟩ := by
  cases header <;> rfl

end Ghost.Iteration

#print axioms Ghost.Iteration.stepPasses
#print axioms Ghost.Iteration.bodyCalledIff
#print axioms Ghost.Iteration.headerFailure
#print axioms Ghost.Iteration.cleanHeader
#print axioms Ghost.Iteration.peekOnlyHeader
