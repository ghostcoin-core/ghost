import ImportRows

namespace Ghost.Import

theorem countRows : observations.length = 62 := by decide

set_option maxHeartbeats 2400000 in
theorem matchesNode : observations.all rowMatches = true := by decide

theorem passesValues :
    nodeImport withReceipt = .write true ⟨[12],[14],9⟩ := by decide

theorem haltsAtGas :
    nodeImport {withReceipt with gas := 0, bloom := 42} = .stop (.post .gas) := by decide

theorem batchStopsAtSecond :
    measured .processor 2 true = ⟨false, some 1, 2,2,1,1,1,1⟩ := by decide

theorem retainsTwo :
    measured .coinMarker 3 true = ⟨false,some 2,3,3,3,3,3,2⟩ := by decide

theorem storesOnly : measured .valid 0 false = ⟨true,none,1,1,1,1,1,0⟩ := by decide

end Ghost.Import

#print axioms Ghost.Import.countRows
#print axioms Ghost.Import.matchesNode
#print axioms Ghost.Import.passesValues
#print axioms Ghost.Import.haltsAtGas
#print axioms Ghost.Import.batchStopsAtSecond
#print axioms Ghost.Import.retainsTwo
#print axioms Ghost.Import.storesOnly
