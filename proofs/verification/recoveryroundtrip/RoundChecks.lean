import RoundObserved

namespace Ghost.RecoveryRoundtrip

open PathRecovery

theorem coverage :
    observed.labels.length = 4 ∧ observed.x.writes.length = 6 ∧ observed.y.writes.length = 5 ∧
    observed.original.values = [127,0,256,55] ∧ observed.committed.values = [19,512,0,55] ∧
    observed.original = observed.restored ∧ observed.original.id = 1 ∧ observed.committed.id = 2 :=
  by decide

theorem copiedMaps : capture observed observed.middle = observed.copied := by decide

theorem committedMaps : capture observed observed.last = observed.final := by decide

theorem observedSlots : (row observed.base observed.last).slots.length = 3 ∧
    observed.labels.map (StateFinal.get .trie (StateFinal.nodeCommit observed.last.obj)) =
      observed.committed.values := by decide

theorem fiveTables : writeHistory observed.record = observed.history := by decide

theorem recoveredDisk :
    observed.readback = some ⟨observed.restored.id,observed.restored.root,observed.restored.slim,
      observed.restored.values.map some,some observed.original.id,none⟩ := by decide

end Ghost.RecoveryRoundtrip

#print axioms Ghost.RecoveryRoundtrip.coverage
#print axioms Ghost.RecoveryRoundtrip.copiedMaps
#print axioms Ghost.RecoveryRoundtrip.committedMaps
#print axioms Ghost.RecoveryRoundtrip.observedSlots
#print axioms Ghost.RecoveryRoundtrip.fiveTables
#print axioms Ghost.RecoveryRoundtrip.recoveredDisk
