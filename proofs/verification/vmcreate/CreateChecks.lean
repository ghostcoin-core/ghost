import CreateObserved

namespace Ghost.VMCreate

open Ghost.VMFlow (addressLabel)

def callbacks := observed.filterMap fun t => t.observed.callback

def byResult (code : Exit) := observed.filter (fun t => t.observed.reason == some code)

theorem counts :
    observed.length = 56 ∧ (observed.map (fun t => t.events.length)).sum = 645 ∧
    callbacks.length = 40 ∧ (callbacks.map (fun a => a.response.events.length)).sum = 176 ∧
    (observed.map Trial.name).Nodup := by decide +kernel

theorem outcomes :
    (byResult .deployed).length = 26 ∧
    (byResult .exception).length = 4 ∧
    (byResult .reverted).length = 6 ∧
    (byResult .unpaid).length = 2 ∧
    (byResult .prefix).length = 2 ∧
    (byResult .funds).length = 2 ∧
    (byResult .nonce).length = 2 ∧
    (byResult .collision).length = 4 ∧
    (observed.filter fun t => t.observed.status).length = 38 ∧
    (observed.filter fun t => t.observed.why == .reverted).length = 6 ∧
    ((byResult .deployed).filter fun t => !t.observed.status).length = 8 := by decide +kernel

theorem bothMethods (kind : Method) :
    (observed.filter fun t => t.events.any (fun e => e.opcode == kind.byte)).length = 28 ∧
    (callbacks.filter fun x => x.input.kind == kind).length = 20 ∧
    (callbacks.any fun x => x.input.kind == kind && x.response.reason == .unpaid) ∧
    (callbacks.any fun x => x.input.kind == kind && x.response.reason == .deployed &&
      x.response.gas == 0 && x.response.data == [66]) := by cases kind <;> decide +kernel

theorem plainInitialization : plainInit.all check := by decide +kernel
theorem plainExits : plainExit.all check := by decide +kernel
theorem saltedInitialization : saltedInit.all check := by decide +kernel
theorem saltedExits : saltedExit.all check := by decide +kernel

theorem compiled : observed.all check := by
  simp only [observed,List.all_append,plainInitialization,plainExits,saltedInitialization,saltedExits]
  rfl

theorem correspondence {t : Trial} (present : t ∈ observed) :
    ∃ tr, Checked t tr := canonical (List.all_eq_true.mp compiled _ present)

theorem replay {t : Trial} (present : t ∈ observed)
    {r : Rollback.Reference} (valid : Rollback.Valid r)
    {base : Rollback.Account} {label : Label}
    (sync : Matches (addressLabel 22) base label t.creation (VMFlow.view r) (initial t.creation t.warm)) :
    ∃ tr after, Checked t tr ∧
      VMCalls.execute (Rollback.project r) (outer (addressLabel 22) label t.creation tr) = some after ∧
      Matches (addressLabel 22) base label t.creation after.journal.ledger.view t.observed.snapshot ∧
      (t.observed.status = false → after.journal = r.current ∧
        after.validRevisions = (Rollback.project r).validRevisions) := by
  obtain ⟨tr,agrees⟩ := correspondence present
  obtain ⟨after,result⟩ := database agrees valid sync
  exact ⟨tr,after,agrees,result⟩

theorem compiledLimits :
    limits.length = 8 ∧ limits.all limitCheck ∧
    (limits.filter (fun t => t.size = maximumCode)).length = 4 ∧
    (limits.filter (fun t => t.observed.reason == .oversized)).length = 2 ∧
    (limits.filter (fun t => t.observed.reason == .unpaid)).length = 2 := by decide +kernel

theorem codeBoundary {t : LimitTrial} (present : t ∈ limits) (address : Nat) :
    ∃ r, host (emptyTarget address) t.request = some r ∧
      r.data = List.replicate t.size 0 ∧ stored address t.request r = t.observed :=
  limitRun (List.all_eq_true.mp compiledLimits.2.1 _ present) address

theorem conservedBalances {t : Trial} (present : t ∈ observed) :
    t.observed.snapshot.balance + (t.observed.snapshot.target.getD {}).balance =
      t.creation.balance + t.creation.prior.balance := by
  obtain ⟨tr,agrees⟩ := correspondence present
  rw [← agrees.observations.2]
  exact conserved agrees.settled.execution t.warm

end Ghost.VMCreate

#print axioms Ghost.VMCreate.counts
#print axioms Ghost.VMCreate.outcomes
#print axioms Ghost.VMCreate.bothMethods
#print axioms Ghost.VMCreate.plainInitialization
#print axioms Ghost.VMCreate.plainExits
#print axioms Ghost.VMCreate.saltedInitialization
#print axioms Ghost.VMCreate.saltedExits
#print axioms Ghost.VMCreate.compiled
#print axioms Ghost.VMCreate.correspondence
#print axioms Ghost.VMCreate.replay
#print axioms Ghost.VMCreate.compiledLimits
#print axioms Ghost.VMCreate.codeBoundary
#print axioms Ghost.VMCreate.conservedBalances
