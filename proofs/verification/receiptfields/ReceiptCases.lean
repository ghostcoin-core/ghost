import ReceiptCodes
import ReceiptObserved

namespace Ghost.ReceiptFields

theorem compiledReads :
    observed.length = 20 ∧ ∀ pair ∈ observed, predict pair.1 = pair.2 := by decide

theorem compiledKinds : observedCodes = (List.range 128).map checkCode := by decide

theorem compiledStatus :
    observedTags.length = 10 ∧ ∀ pair ∈ observedTags, nodeStatus pair.1 = pair.2 := by decide

theorem compiledMixed :
    (observed.head?.bind fun pair => pair.2.full).map (List.map Receipt.kind) =
      some [0x50,0x51,0x52,0x53,0x54,0x55,0x56,0x57,0x58] := by decide

-- Two LOG calls, a reverting call between them and an account creation,
-- observed again after a database close and reopen.
theorem compiledExecution :
    (observed[1]?.bind fun pair => pair.2.full).map (List.map summary) =
      some [⟨82,true,84503,84503⟩, ⟨82,false,84509,169012⟩,
            ⟨82,true,84503,253515⟩, ⟨82,true,115744,369259⟩] ∧
    (observed[1]?.map fun pair => pair.2.live.map fun e => (e.txIndex,e.index)) =
      some [(0,0),(2,1)] := by decide

end Ghost.ReceiptFields

#print axioms Ghost.ReceiptFields.compiledReads
#print axioms Ghost.ReceiptFields.compiledKinds
#print axioms Ghost.ReceiptFields.compiledStatus
#print axioms Ghost.ReceiptFields.compiledMixed
#print axioms Ghost.ReceiptFields.compiledExecution
