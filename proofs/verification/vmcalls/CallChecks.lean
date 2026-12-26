import CallObserved
import CallStack
import CallRefund

namespace Ghost.VMCalls

open Ghost.Rollback

theorem counts : observed.length = 45 ∧
    (observed.filter fun e => e.sub.isSome).length = 12 ∧
    (observed.filter fun e => e.input.isSome).length = 33 ∧
    (observed.filter fun e => decide (e.exit.result = .revert)).length = 7 ∧
    (observed.filter fun e => decide (e.exit.result = .exception)).length = 7 ∧
    (observed.filter fun e => decide (e.path = .refused .depth)).length = 4 ∧
    (observed.filter fun e => e.resumed.isNone).length = 3 := by decide

theorem compiled : observed.all agrees = true := by decide

theorem compiledJournal : observed.all stateAgrees = true := by decide

theorem compiledCall {e : Observation} (row : e ∈ observed) :
    Funded e.site ∧ dispatch e.kind e.parent e.target e.site.args = e.path ∧
      parentResult e.site e.memory e.path e.exit = e.resumed ∧
      (∀ out, e.resumed = some out → out.gas + 100 ≤ e.gas) := by
  have test := List.all_eq_true.mp compiled _ row
  simp only [agrees,decide_eq_true_eq] at test
  obtain ⟨fit,_,debitEq,charged,_,route,_,bound,returned⟩ := test
  have paid : Funded e.site := ⟨by change VMMemory.Ready ⟨32,3⟩; unfold VMMemory.Ready; decide,fit,debitEq ▸ charged⟩
  rw [route] at returned
  refine ⟨paid,route,returned,?_⟩
  intro out actual
  exact (resumeGas paid (fun _ _ => bound) (returned.trans actual)).1

-- The executable journal replay (including reverse iteration and revision
-- lookup) produces the same measured post-state as the compiled fixture.
theorem compiledReplay {e : Observation} (row : e ∈ observed) :
    ∃ last, execute (project (initial e)) (observedWork e) = some last ∧
      last.nextRevisionId = e.snapshotsTaken ∧
      sample e last.journal.ledger.view = e.after := by
  have test := List.all_eq_true.mp compiledJournal _ row
  simp only [stateAgrees,decide_eq_true_eq] at test
  have run := nestedScopes (initial e) (validStart _ _) (observedWork e)
  exact ⟨_,run.run,test.2.1,test.2.2⟩

theorem storeCounts : stores.length = 104 ∧ (stores.filter fun e => e.quote.isNone).length = 4 ∧
    (stores.filter fun e => !e.paid).length = 24 := by decide

theorem compiledStores : stores.all storeAgrees = true := by decide

theorem paidStores {e : StoreObservation} (observedRow : e ∈ stores) (funded : e.paid = true) :
    ∃ q, checkStore e.gas e.original e.current e.value e.warm = some q ∧
      q.cost ≤ e.gas ∧ q.update e.before = some e.updated := by
  have seen := List.all_eq_true.mp compiledStores _ observedRow
  cases h : checkStore e.gas e.original e.current e.value e.warm with
  | none => simp [storeAgrees,h,funded] at seen
  | some q =>
    simp only [storeAgrees,h,decide_eq_true_eq] at seen
    exact ⟨q,rfl,seen.2.2.2.mp funded,seen.2.1⟩

end Ghost.VMCalls

#print axioms Ghost.VMCalls.counts
#print axioms Ghost.VMCalls.compiled
#print axioms Ghost.VMCalls.compiledJournal
#print axioms Ghost.VMCalls.compiledCall
#print axioms Ghost.VMCalls.compiledReplay
#print axioms Ghost.VMCalls.storeCounts
#print axioms Ghost.VMCalls.compiledStores
#print axioms Ghost.VMCalls.paidStores
