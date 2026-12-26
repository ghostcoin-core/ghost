import RevisionExecution
import RevisionChecks
import StatefulInspect

namespace Ghost.VMRevisions

open Ghost.VMStateful (Request Run Trial Samples Agrees inspect resolve Durable)
open Ghost.VMShared (base passiveAccount SingleCall)
open Ghost.VMCalls (save nestedScopes)
open Ghost.Rollback (Reference Database project validSave)

variable {t : Trial} {tr : Run} {j : Series} {d : Request} {r : Reference}

structure Paired (t : Trial) (tr : Run) (j : Series) : Prop where
  execution : Agrees t tr
  equality : series (t.request tr) (seed t) tr = j

theorem paired {i : Nat} (seen : VMStateful.observed[i]? = some t) :
    ∃ j tr, samples[i]? = some (t.name,j) ∧ Paired t tr j := by
  obtain ⟨⟨name,j⟩,sample,check⟩ := (compared compiled).2 i t seen
  have accepted := List.all_eq_true.mp executions t (List.mem_of_getElem? seen)
  obtain ⟨tr,execution⟩ := VMStateful.canonical accepted
  simp only [agrees,execution.ran,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at check
  rw [← check.1] at sample
  exact ⟨j,tr,sample,execution,check.2⟩

theorem indexed {i : Nat} {name : String} (seen : samples[i]? = some (name,j)) :
    ∃ t tr, VMStateful.observed[i]? = some t ∧ name = t.name ∧ Paired t tr j := by
  have size := (compared compiled).1
  have h : i < VMStateful.observed.length := by
    rw [size]
    exact List.getElem?_eq_some_iff.mp seen |>.choose
  have prior := List.getElem?_eq_getElem h
  obtain ⟨k,tr,sample,ok⟩ := paired prior
  rw [seen] at sample
  cases sample
  exact ⟨_,tr,prior,rfl,ok⟩

structure Readback (t : Trial) (tr : Run) (sent returned last : Database) : Prop where
  stages : Samples (t.request tr) base passiveAccount (seed t) tr sent returned last
  first : inspect (t.request tr) sent.journal.ledger.view = t.observed.entered
  middle : inspect (t.request tr) returned.journal.ledger.view = t.observed.exited
  final : inspect (t.request tr) last.journal.ledger.view = t.observed.final
  durable : Durable.project (inspect (t.request tr) last.journal.ledger.view) = t.observed.durable
  logs : (last.journal.ledger.view.logs (t.request tr).p.context.transaction).map
    (resolve (t.request tr) tr) = t.observed.entries.map some

theorem readback (accepted : Agrees t tr) :
    let d := t.request tr
    Readback t tr (project (entered d (seed t) tr)) (project (back d (seed t) tr))
      (project (completed d (seed t) tr)) := by
  have ready := prepared accepted
  have peer : passiveAccount.balance = (t.request tr).peer.balance := by
    rw [Request.peer,targetAddress accepted]
    rfl
  obtain ⟨sent,returned,last,stages,inspected,exited,done,durable,logs⟩ :=
    VMStateful.database accepted ready.valid ready.parent ready.target rfl peer
  have saved := validSave (seed t) ready.valid
  have start := Option.some.inj (stages.entry.symm.trans (nestedScopes _ saved _).run)
  have inner := Option.some.inj (stages.exit.symm.trans (nestedScopes _ saved _).run)
  have full := Option.some.inj (stages.endTx.symm.trans (nestedScopes _ ready.valid _).run)
  subst sent returned last
  exact ⟨stages,inspected,exited,done,durable,logs⟩

-- Same transaction, cut lengths, three sampled databases and log list
-- for both the original interpreter evidence and all seven journals.
theorem correspondence (paired : Paired t tr j) :
    let d := t.request tr
    ∃ a b c e f g h, Executed d (seed t) tr a b c e f g h ∧ Readback t tr c f h ∧
      j = ⟨snapshot d a,snapshot d b,snapshot d c,snapshot d e,snapshot d f,snapshot d g,snapshot d h⟩ := by
  have applied := executeTrace paired.execution.execution.route (seedValid t) tr
  exact ⟨_,_,_,_,_,_,_,applied,readback paired.execution,paired.equality.symm.trans applied.agreement⟩

theorem entryCost (paired : Paired t tr j) :
    j.entering.indices = [2,j.charged.entries.length] ∧
    j.entering.entries.length = j.charged.entries.length + (if (t.request tr).value = 0 then 0 else 2) ∧
    ((t.request tr).k = .static → j.entering.entries = j.charged.entries) := by
  have one := single paired.execution.ran
  have exact := cursors paired.execution.execution.route one (seed t)
  rw [← paired.equality]
  refine ⟨?_,transferOffset paired.execution.execution (prepared paired.execution)⟩
  rw [exact.2.2.1,(prefixEntries t).1]
  rfl

theorem childFailed (paired : Paired t tr j)
    (failed : tr.middle.halt.why.success = false) :
    j.returned.entries = j.charged.entries ∧ j.returned.indices = [2] ∧
    j.returned.caller = j.charged.caller ∧ j.returned.target = j.charged.target ∧
    j.returned.ids = ⟨2,[0]⟩ := by
  have one := single paired.execution.ran
  have exact := cursors paired.execution.execution.route one (seed t)
  have ids := identifiers paired.execution.execution.route one (seed t)
  rw [← paired.equality]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [series,dispatched paired.execution.execution.route,failed]; rfl
  · rw [exact.2.2.2.2.1,failed,(prefixEntries t).1]; rfl
  · rw [series,dispatched paired.execution.execution.route,failed]; rfl
  · rw [series,dispatched paired.execution.execution.route,failed]; rfl
  · rw [ids.2.2.1,failed]; rfl

theorem parentFailed (paired : Paired t tr j) (failed : tr.last.halt.why.success = false) :
    j.final.entries = [.balance (VMFlow.addressLabel 21) 4000101,.nonce (VMFlow.addressLabel 21) 0] ∧
    j.final.indices = [] ∧ j.final.ids = ⟨2,[]⟩ ∧ j.final.payer = 2 ∧
    j.final.caller = 0 ∧ j.final.target = 0 := by
  have one := single paired.execution.ran
  have ids := identifiers paired.execution.execution.route one (seed t)
  rw [← paired.equality]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [series,finished,failed]; rfl
  · rw [series,finished,failed]; rfl
  · rw [ids.2.2.2.2,failed]; rfl
  · rw [series,finished,failed]; rfl
  · rw [series,finished,failed]; rfl
  · rw [series,finished,failed]
    change (seed t).current.ledger.dirties (t.request tr).b = 0
    rw [targetAddress paired.execution]
    rfl

-- Even for a read-only child with no journal writes, loss of the live
-- revision distinguishes rollback from successful return. This ties the
-- journal observation to both the child's callback and the receipt.
theorem childSuccess (pair : Paired t tr j) :
    t.observed.callback.call.child.result = .success ↔ j.attempted = j.returned := by
  rw [← pair.execution.observations.2]
  change (VMFlow.childResult tr.middle.halt).result = .success ↔ _
  rw [(VMStateful.childCredit tr.middle).2]
  have route := pair.execution.execution.route
  constructor
  · intro passed
    rw [← pair.equality,series,dispatched route,if_pos passed]
  · intro same
    have ids := identifiers route (single pair.execution.ran) (seed t)
    rw [← pair.equality] at same
    have live := congrArg Point.ids same
    rw [ids.2.1,ids.1,ids.2.2.1] at live
    cases passed : tr.middle.halt.why.success
    · rw [passed] at live
      simp [VMShared.layout] at live
    · rfl

theorem receiptSuccess (pair : Paired t tr j) :
    t.observed.status = true ↔ j.finishing = j.final := by
  rw [← pair.execution.observations.2]
  change tr.last.halt.why.success = true ↔ _
  constructor
  · intro passed
    rw [← pair.equality,series,finished,if_pos passed]
  · intro same
    have ids := identifiers pair.execution.execution.route (single pair.execution.ran) (seed t)
    rw [← pair.equality] at same
    have live := congrArg Point.ids same
    rw [ids.2.2.2.1,ids.2.2.1,ids.2.2.2.2] at live
    cases passed : tr.last.halt.why.success
    · rw [passed] at live
      cases nested : tr.middle.halt.why.success <;> simp [VMShared.layout,nested] at live
    · rfl

end Ghost.VMRevisions

#print axioms Ghost.VMRevisions.paired
#print axioms Ghost.VMRevisions.indexed
#print axioms Ghost.VMRevisions.readback
#print axioms Ghost.VMRevisions.correspondence
#print axioms Ghost.VMRevisions.entryCost
#print axioms Ghost.VMRevisions.childFailed
#print axioms Ghost.VMRevisions.parentFailed
#print axioms Ghost.VMRevisions.childSuccess
#print axioms Ghost.VMRevisions.receiptSuccess
