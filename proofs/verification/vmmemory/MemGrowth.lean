import MemProof

namespace Ghost.VMMemory

theorem resizedData (xs : List UInt8) (n : Nat) :
    resizeData xs n = xs ++ List.replicate (n-xs.length) 0 ∧
    (resizeData xs n).length = max xs.length n := by
  by_cases grow : xs.length < n
  · simp [resizeData,grow,Nat.max_eq_right (Nat.le_of_lt grow)]
    omega
  · have empty : n-xs.length = 0 := by omega
    simp [resizeData,grow,empty,Nat.max_eq_left (Nat.le_of_not_lt grow)]

theorem preserves (xs : List UInt8) (n : Nat) :
    (resizeData xs n).take xs.length = xs ∧
    (resizeData xs n).drop xs.length = List.replicate (n-xs.length) 0 := by
  rw [(resizedData xs n).1]
  simp

theorem dataStep {op : Op} {m : Memory} {a : Args} {c : Context} {gas : Nat}
    (included : op ∈ ops) (ok : Ready m) (fitGas : gas < modulus) (xs : List UInt8)
    (backing : xs.length = m.bytes) (enter : (charge op a c m gas).status = .enter) :
    let data := resizeData xs (align (need a op.shape))
    let out := charge op a c m gas
    data.length = out.mem.bytes ∧ data.take m.bytes = xs ∧
      data.drop m.bytes = List.replicate (out.mem.bytes-m.bytes) 0 := by
  have saved := preserves xs (align (need a op.shape))
  have size := (resizedData xs (align (need a op.shape))).2
  rw [backing] at saved size
  have result := (correct included ok fitGas a c).exact enter
  have width : (charge op a c m gas).mem.bytes = max m.bytes (align (need a op.shape)) := by
    rw [result]
    rfl
  have extra : align (need a op.shape)-m.bytes = max m.bytes (align (need a op.shape))-m.bytes := by omega
  rw [extra] at saved
  simpa only [width] using And.intro size saved

-- This includes both MCOPY regions, both call regions, and lengths
-- that are zero even when the associated offset is wider than uint64.
theorem fitted {op : Op} {m : Memory} {a : Args} {c : Context} {gas : Nat}
    (included : op ∈ ops) (ok : Ready m) (fitGas : gas < modulus)
    (enter : (charge op a c m gas).status = .enter)
    {offset count : Nat} (part : (offset,count) ∈ spans a op.shape) :
    count = 0 ∨
      (offset < 2^63 ∧ count < 2^63 ∧ offset+count ≤ (charge op a c m gas).mem.bytes) := by
  by_cases none : count = 0
  · exact .inl none
  obtain ⟨ready,_,enough,_⟩ := stepReady included ok fitGas enter
  exact .inr (readBound enough ready.1 part none)

theorem instruction {code : Nat} {op : Op} {row : VMStack.Row}
    {frame : VMStack.Frame} {stack : VMStack.Data}
    {m : Memory} {gas : Nat} (c : Context) (observed : VMStack.Word)
    (lookup : findOp code = some op) (hit : VMStack.table[code]? = some row)
    (gate : VMStack.nodeGate row frame stack.length = .execute)
    (depth : stack.length ≤ VMStack.limit) (ok : Ready m) (fitGas : gas < modulus) :
    let out := charge op (back stack) c m gas
    Correct op (back stack) c m gas out ∧
    (∀ i ∈ reads op, stack[stack.length-i-1]? = some (back stack i)) ∧
    (out.status = .enter → VMStack.Permitted row stack observed ∧ Ready out.mem) := by
  have included := (selected lookup).1
  refine ⟨correct included ok fitGas _ _,fun i hi => (access lookup hit gate i hi).2,?_⟩
  intro enter
  exact ⟨(VMStack.instruction observed hit depth gate).2,(stepReady included ok fitGas enter).1⟩

end Ghost.VMMemory

#print axioms Ghost.VMMemory.resizedData
#print axioms Ghost.VMMemory.preserves
#print axioms Ghost.VMMemory.dataStep
#print axioms Ghost.VMMemory.fitted
#print axioms Ghost.VMMemory.instruction
