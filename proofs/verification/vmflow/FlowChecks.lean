import FlowObserved

namespace Ghost.VMFlow

theorem fixtures : observed.length = 128 ∧ (observed.map (fun t => t.events.length)).sum = 778 ∧
    (observed.map Trial.name).Nodup := by decide +kernel

-- Separate reductions keep the checker memory bounded per group.
set_option maxHeartbeats 2500000 in
theorem compiledWords : (observed.take 40).all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledState : ((observed.drop 40).take 29).all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledLogs : (((observed.drop 40).drop 29).take 20).all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledAccounts : ((((observed.drop 40).drop 29).drop 20).take 20).all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledDynamic : ((((observed.drop 40).drop 29).drop 20).drop 20).all check := by decide +kernel

theorem joinChecked (rows : List Trial) (n : Nat)
    (left : (rows.take n).all check) (right : (rows.drop n).all check) :
    rows.all check := by
  rw [← List.take_append_drop n rows,List.all_append,left,right]
  rfl

theorem compiled : observed.all check :=
  joinChecked observed 40 compiledWords
    (joinChecked (observed.drop 40) 29 compiledState
      (joinChecked ((observed.drop 40).drop 29) 20 compiledLogs
        (joinChecked (((observed.drop 40).drop 29).drop 20) 20 compiledAccounts compiledDynamic)))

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

theorem accountsObserved : exercised 49 ∧ exercised 59 ∧ exercised 60 ∧ exercised 63 ∧
    (observed.filter (fun t => t.peers.isSome)).length = 20 ∧
    (observed.filter (fun t => (t.peers.getD {}).prewarm && t.observed.status)).length = 2 := by
  decide +kernel

theorem dynamicObserved : exercised 10 ∧ exercised 32 ∧
    (observed.map fun t => t.observed.requests.length).sum = 10 ∧
    (observed.filter fun t => !t.observed.status && !t.observed.requests.isEmpty).length = 2 := by
  decide +kernel

end Ghost.VMFlow

#print axioms Ghost.VMFlow.fixtures
#print axioms Ghost.VMFlow.compiledWords
#print axioms Ghost.VMFlow.compiledState
#print axioms Ghost.VMFlow.compiledLogs
#print axioms Ghost.VMFlow.compiledAccounts
#print axioms Ghost.VMFlow.compiledDynamic
#print axioms Ghost.VMFlow.joinChecked
#print axioms Ghost.VMFlow.compiled
#print axioms Ghost.VMFlow.realFrames
#print axioms Ghost.VMFlow.scalarObserved
#print axioms Ghost.VMFlow.sourceObserved
#print axioms Ghost.VMFlow.logObserved
#print axioms Ghost.VMFlow.copyObserved
#print axioms Ghost.VMFlow.accountsObserved
#print axioms Ghost.VMFlow.dynamicObserved
