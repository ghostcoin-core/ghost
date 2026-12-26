import FlowHostChecks

namespace Ghost.VMFlow

theorem fixtures : observed.length = 201 ∧ (observed.map (fun t => t.events.length)).sum = 1666 ∧
    (observed.map Trial.name).Nodup := by decide +kernel

-- Each group is elaborated and reduced independently.
set_option maxHeartbeats 2500000 in
theorem compiledWords : observedWords.all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledState : observedState.all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledLogs : observedLogs.all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledAccounts : observedAccounts.all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledDynamic : observedDynamic.all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledCancellation : observedCancellation.all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledReleases : observedReleases.all check := by decide +kernel

theorem joinChecked {left right : List Trial}
    (prior : left.all check) (later : right.all check) : (left ++ right).all check := by
  rw [List.all_append,prior,later]
  rfl

theorem compiled : observed.all check := by
  have base := joinChecked (joinChecked compiledWords compiledState) compiledLogs
  have words := joinChecked (joinChecked base compiledAccounts) compiledDynamic
  have terminals := joinChecked (joinChecked words compiledCancellation) compiledReleases
  have calls := joinChecked (joinChecked terminals compiledValueCalls) compiledContextCalls
  exact joinChecked (joinChecked (joinChecked calls compiledPayments) compiledReturnData) compiledCallerExits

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
    (observed.map fun t => t.observed.logs.length).sum = 12 := by decide +kernel

theorem copyObserved :
    exercised 62 ∧ observedCopies.length = 12 ∧ observedCopies.all copyAgrees ∧
    (observedCopies.filter (fun t => t.reverted && t.after.isSome)).length = 4 ∧
    (observedCopies.filter (fun t => !t.reverted && t.after.isSome)).length = 4 := by decide +kernel

theorem accountsObserved : exercised 49 ∧ exercised 59 ∧ exercised 60 ∧ exercised 63 ∧
    (observed.filter (fun t => t.peers.isSome)).length = 81 ∧
    (observed.filter (fun t => (t.peers.getD {}).prewarm && t.observed.status)).length = 7 := by
  decide +kernel

theorem dynamicObserved : exercised 10 ∧ exercised 32 ∧
    (observed.map fun t => t.observed.requests.length).sum = 10 ∧
    (observed.filter fun t => !t.observed.status && !t.observed.requests.isEmpty).length = 2 := by
  decide +kernel

theorem cancelObserved :
    (observed.filter (fun t => t.trigger.isSome)).length = 13 ∧
    observedCancellation.all (fun t => t.trigger.isSome) ∧
    (observedCancellation.filter (fun t => t.observed.status)).length = 8 ∧
    (observedCancellation.filter (fun t => t.observed.why == .reverted)).length = 2 ∧
    (observedCancellation.filter (fun t => t.observed.why.exceptional)).length = 2 := by decide +kernel

theorem realSchedules {t : Trial} {index : Nat} (recorded : t ∈ observed)
    (selected : t.trigger = some index) :
    ∃ tr qs, timedRun t.frame (t.gas+1) index (start t.frame t.gas) = some tr ∧
      tr.events = t.events ∧ summary t.program t.offer tr.halt = t.observed ∧
      Settled t.program t.offer t.gas t.intrinsic 17000 800000 4000101 817000 tr qs :=
  trialSchedule (List.all_eq_true.mp compiled _ recorded) selected

theorem releaseObserved :
    exercised 255 ∧ observedReleases.length = 20 ∧
    (observedReleases.all fun t => t.events.any (fun e => e.opcode == 255)) ∧
    (observedReleases.filter fun t => t.observed.status).length = 13 ∧
    (observedReleases.filter fun t => t.observed.why == .noGas).length = 5 ∧
    (observedReleases.filter fun t => t.observed.why == .policy).length = 1 ∧
    (observedReleases.filter fun t => t.observed.why == .underflow).length = 1 ∧
    (observedReleases.filter fun t => t.observed.counter == 4800 && t.observed.status).length = 1 ∧
    (observedReleases.filter fun t => t.observed.status && (t.peers.getD {}).policy).length = 1 := by decide +kernel

def nested := observed.flatMap Trial.nested

theorem childCoverage :
    nested.length = 35 ∧ (nested.map (fun t => t.events.length)).sum = 190 ∧
    (nested.filter fun t => t.events.isEmpty).length = 2 ∧
    (nested.filter fun t => t.exchange.child.result == .success).length = 21 ∧
    (nested.filter fun t => t.exchange.child.result == .revert).length = 8 ∧
    (nested.filter fun t => t.exchange.child.result == .exception).length = 6 := by decide +kernel

theorem allRoutes (kind : VMCalls.Kind) (result : VMCalls.Exit) :
    exercised (VMCalls.opcode kind) ∧
    nested.any (fun t => t.exchange.kind == kind && t.exchange.child.result == result) := by
  cases kind <;> cases result <;> decide +kernel

theorem realChildren {t : Trial} (recorded : t ∈ observed) {tr : Trace}
    (done : run t.program (t.gas+1) (start t.program t.gas) = some tr) :
    MatchesChildren t.program tr ∧ tr.halt.world.contacts = t.nested.map ChildTrial.exchange ∧
    ∀ child ∈ t.nested, childCheck t.program child := by
  obtain ⟨full,same⟩ := trialContacts (List.all_eq_true.mp compiled _ recorded) done
  exact ⟨matchedTrial (List.all_eq_true.mp compiled _ recorded) done,full,List.all_eq_true.mp same⟩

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
#print axioms Ghost.VMFlow.childCoverage
#print axioms Ghost.VMFlow.allRoutes
#print axioms Ghost.VMFlow.realChildren
