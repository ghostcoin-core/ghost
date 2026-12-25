import BlockGasRows

namespace Ghost.BlockGas

set_option maxRecDepth 8192 in
theorem poolCount : poolRows.length = 135 := by decide
theorem receiptCount : receiptRows.length = 24 := by decide

set_option maxRecDepth 8192 in
theorem observedPool : poolRows.all poolAgrees = true := by decide

theorem observedReceipts : receiptRows.all receiptAgrees = true := by decide

theorem mixed : (run ⟨50,0⟩ sample).map Trace.receipts = some
    [⟨0x52,false,23,23⟩,⟨0x56,true,0,23⟩,⟨0x50,true,12,35⟩,⟨0x57,true,9,44⟩] := by decide

theorem mixedEnd : (run ⟨50,0⟩ sample).map Trace.meter = some ⟨6,44⟩ := by decide

theorem mixedShort : run ⟨49,0⟩ sample = none ∧ charge sample = 44 := by decide

theorem exactBound : step ⟨48,cap - 49⟩ account =
    .ok ⟨25,cap - 26⟩ ⟨0x52,false,23,cap - 26⟩ := by decide

theorem justEnough : step ⟨12,cap - 13⟩ privateTx =
    .ok ⟨0,cap - 1⟩ ⟨0x50,true,12,cap - 1⟩ := by decide

theorem creditBound : nodeReturn (cap - 1) 0 = some (cap - 1) ∧
    nodeReturn (cap - 1) 1 = none := by decide

theorem refusal : step ⟨48,0⟩ {account with tx := {kind := 0x52, handlerOK := false}} =
    .refuse ∧ step ⟨48,0⟩ {account with tx := {kind := 0}} = .refuse := by decide

end Ghost.BlockGas

#print axioms Ghost.BlockGas.poolCount
#print axioms Ghost.BlockGas.receiptCount
#print axioms Ghost.BlockGas.observedPool
#print axioms Ghost.BlockGas.observedReceipts
#print axioms Ghost.BlockGas.mixed
#print axioms Ghost.BlockGas.mixedEnd
#print axioms Ghost.BlockGas.mixedShort
#print axioms Ghost.BlockGas.exactBound
#print axioms Ghost.BlockGas.justEnough
#print axioms Ghost.BlockGas.creditBound
#print axioms Ghost.BlockGas.refusal
