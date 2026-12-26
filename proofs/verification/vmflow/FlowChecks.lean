import FlowObserved

namespace Ghost.VMFlow

theorem fixtures : observed.length = 89 ∧ (observed.map (fun t => t.events.length)).sum = 526 ∧
    (observed.map Trial.name).Nodup := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiled : observed.all check := by decide +kernel

theorem realFrames {t : Trial} (recorded : t ∈ observed) :
    ∃ tr qs, run t.program (t.gas+1) (start t.program t.gas) = some tr ∧
      Result t.program t.gas (start t.program t.gas) tr ∧
      tr.events = t.events ∧ summary t.program t.offer tr.halt = t.observed ∧
      Settled t.program t.offer t.gas t.intrinsic 17000 800000 4000101 817000 tr qs :=
  canonical (List.all_eq_true.mp compiled _ recorded)

def exercised (op : Nat) := observed.any fun t => t.observed.status &&
  t.events.any (fun e => e.opcode == op)

theorem scalarObserved (op : Scalar) : exercised op.code := by cases op <;> decide +kernel

theorem sourceObserved (field : Source) : exercised field.code := by cases field <;> decide +kernel

theorem logObserved :
    exercised 160 ∧ exercised 161 ∧ exercised 162 ∧ exercised 163 ∧ exercised 164 ∧
    (observed.map fun t => t.observed.logs.length).sum = 9 := by decide +kernel

theorem copyObserved :
    exercised 62 ∧ observedCopies.length = 12 ∧ observedCopies.all copyAgrees ∧
    (observedCopies.filter (fun t => t.reverted && t.after.isSome)).length = 4 ∧
    (observedCopies.filter (fun t => !t.reverted && t.after.isSome)).length = 4 := by decide +kernel

end Ghost.VMFlow

#print axioms Ghost.VMFlow.fixtures
#print axioms Ghost.VMFlow.compiled
#print axioms Ghost.VMFlow.realFrames
#print axioms Ghost.VMFlow.scalarObserved
#print axioms Ghost.VMFlow.sourceObserved
#print axioms Ghost.VMFlow.logObserved
#print axioms Ghost.VMFlow.copyObserved
