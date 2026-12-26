import FlowObserved

namespace Ghost.VMFlow

theorem fixtures : observed.length = 160 ∧ (observed.map (fun t => t.events.length)).sum = 895 ∧
    (observed.map Trial.name).Nodup := by decide +kernel

-- Separate reductions keep the checker memory bounded per group.
def stateRows := observed.drop 40
def logRows := stateRows.drop 29
def accountRows := logRows.drop 20
def dynamicRows := accountRows.drop 20
def cancelTail := dynamicRows.drop 19
def cancelRows := cancelTail.take 12
def releaseRows := cancelTail.drop 12

set_option maxHeartbeats 2500000 in
theorem compiledWords : (observed.take 40).all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledState : (stateRows.take 29).all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledLogs : (logRows.take 20).all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledAccounts : (accountRows.take 20).all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledDynamic : (dynamicRows.take 19).all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledCancellation : cancelRows.all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledReleases : releaseRows.all check := by decide +kernel

theorem joinChecked (rows : List Trial) (n : Nat)
    (left : (rows.take n).all check) (right : (rows.drop n).all check) :
    rows.all check := by
  rw [← List.take_append_drop n rows,List.all_append,left,right]
  rfl

theorem compiled : observed.all check :=
  joinChecked observed 40 compiledWords
    (joinChecked stateRows 29 compiledState
      (joinChecked logRows 20 compiledLogs
        (joinChecked accountRows 20 compiledAccounts
          (joinChecked dynamicRows 19 compiledDynamic
            (joinChecked cancelTail 12 compiledCancellation compiledReleases)))))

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
    (observed.map fun t => t.observed.logs.length).sum = 11 := by decide +kernel

theorem copyObserved :
    exercised 62 ∧ observedCopies.length = 12 ∧ observedCopies.all copyAgrees ∧
    (observedCopies.filter (fun t => t.reverted && t.after.isSome)).length = 4 ∧
    (observedCopies.filter (fun t => !t.reverted && t.after.isSome)).length = 4 := by decide +kernel

theorem accountsObserved : exercised 49 ∧ exercised 59 ∧ exercised 60 ∧ exercised 63 ∧
    (observed.filter (fun t => t.peers.isSome)).length = 40 ∧
    (observed.filter (fun t => (t.peers.getD {}).prewarm && t.observed.status)).length = 3 := by
  decide +kernel

theorem dynamicObserved : exercised 10 ∧ exercised 32 ∧
    (observed.map fun t => t.observed.requests.length).sum = 10 ∧
    (observed.filter fun t => !t.observed.status && !t.observed.requests.isEmpty).length = 2 := by
  decide +kernel

theorem cancelObserved :
    (observed.filter (fun t => t.trigger.isSome)).length = 12 ∧
    cancelRows.all (fun t => t.trigger.isSome) ∧
    (cancelRows.filter (fun t => t.observed.status)).length = 8 ∧
    (cancelRows.filter (fun t => t.observed.why == .reverted)).length = 2 ∧
    (cancelRows.filter (fun t => t.observed.why.exceptional)).length = 2 := by decide +kernel

theorem realSchedules {t : Trial} {index : Nat} (recorded : t ∈ observed)
    (selected : t.trigger = some index) :
    ∃ tr qs, timedRun t.frame (t.gas+1) index (start t.frame t.gas) = some tr ∧
      tr.events = t.events ∧ summary t.program t.offer tr.halt = t.observed ∧
      Settled t.program t.offer t.gas t.intrinsic 17000 800000 4000101 817000 tr qs :=
  trialSchedule (List.all_eq_true.mp compiled _ recorded) selected

theorem releaseObserved :
    exercised 255 ∧ releaseRows.length = 20 ∧
    (releaseRows.all fun t => t.events.any (fun e => e.opcode == 255)) ∧
    (releaseRows.filter fun t => t.observed.status).length = 13 ∧
    (releaseRows.filter fun t => t.observed.why == .noGas).length = 5 ∧
    (releaseRows.filter fun t => t.observed.why == .policy).length = 1 ∧
    (releaseRows.filter fun t => t.observed.why == .underflow).length = 1 ∧
    (releaseRows.filter fun t => t.observed.counter == 4800 && t.observed.status).length = 1 ∧
    (releaseRows.filter fun t => t.observed.status && (t.peers.getD {}).policy).length = 1 := by decide +kernel

end Ghost.VMFlow

#print axioms Ghost.VMFlow.fixtures
#print axioms Ghost.VMFlow.compiledWords
#print axioms Ghost.VMFlow.compiledState
#print axioms Ghost.VMFlow.compiledLogs
#print axioms Ghost.VMFlow.compiledAccounts
#print axioms Ghost.VMFlow.compiledDynamic
#print axioms Ghost.VMFlow.compiledCancellation
#print axioms Ghost.VMFlow.compiledReleases
#print axioms Ghost.VMFlow.joinChecked
#print axioms Ghost.VMFlow.compiled
#print axioms Ghost.VMFlow.realFrames
#print axioms Ghost.VMFlow.scalarObserved
#print axioms Ghost.VMFlow.sourceObserved
#print axioms Ghost.VMFlow.logObserved
#print axioms Ghost.VMFlow.copyObserved
#print axioms Ghost.VMFlow.accountsObserved
#print axioms Ghost.VMFlow.dynamicObserved
#print axioms Ghost.VMFlow.cancelObserved
#print axioms Ghost.VMFlow.realSchedules
#print axioms Ghost.VMFlow.releaseObserved
