import SiblingObservation
import SiblingUnique
import SiblingChecks

namespace Ghost.VMSiblings

open Ghost.VMFlow (view usage logRefs)
open Ghost.VMShared (base passiveAccount)
open Ghost.Rollback (Database project revert validSave)
open Ghost.VMCalls (copyRun save)

variable {t : Trial} {tr : Batch}

def Trial.start (t : Trial) := initial t.input.env t.gas
def Trial.peer (t : Trial) := firstPeer t.input.env

structure Agrees (t : Trial) (tr : Batch) : Prop where
  admitted : t.input.admitted
  ran : t.ran = some tr
  checked : Verified t.input.env t.gas t.start t.peer tr
  compared : t.summary tr = t.observed

theorem canonical (accepted : check t) : ∃ tr, Agrees t tr := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at accepted
  obtain ⟨⟨⟨⟨ready,profile⟩,wide⟩,small⟩,matchRows⟩ := accepted
  cases ran : t.ran with
  | none => simp [ran] at matchRows
  | some tr =>
    simp only [ran,decide_eq_true_eq] at matchRows
    have checked := replayed (e := t.input.env) ⟨wide,(VMFlow.supportExact _).mp profile⟩
      (firstReady t.input.env t.gas small) ran
    exact ⟨tr,ready,ran,checked,matchRows⟩

theorem correspondence (present : t ∈ observed) : ∃ tr, Agrees t tr :=
  canonical (List.all_eq_true.mp compiled _ present)

theorem replayUnique (present : t ∈ observed) {n : Nat} {cuts : List (Nat × Nat)}
    (also : replay t.input.env n cuts t.start t.peer = some tr) :
    t.stop = n ∧ t.cuts = cuts ∧ Agrees t tr := by
  obtain ⟨prior,ok⟩ := correspondence present
  obtain ⟨stop,eq,rfl⟩ := unique ok.ran also
  exact ⟨stop,eq,ok⟩

theorem prepared (t : Trial) :
    let e := t.input.env
    Match e.p e.b e.target base passiveAccount t.start.world t.peer (view t.input.r) ∧
    Rollback.Valid t.input.r ∧ VMRevisions.Counted t.input.r.current ∧
    e.p.context.address ≠ e.b := by
  let q := t.over VMStateful.ordinaryCalls[0]
  refine ⟨firstMatch (e := t.input.env) (VMRevisions.initialParent q) ?_,
    VMRevisions.seedValid q,VMRevisions.seedCounts q,?_⟩
  · have seen := VMRevisions.initialChild q
    exact ⟨seen.storage,seen.warm,seen.transit⟩
  · exact (by decide : VMFlow.addressLabel 22 ≠ 0x1031)

theorem Agrees.warm (ok : Agrees t tr) :
    ∀ site ∈ (tr.sites t.input.env).drop 1, site.env.warm = true :=
  laterWarm ok.checked (prepared t).1

theorem Agrees.fee (ok : Agrees t tr) :
    let u := usage tr.tail.halt
    let o := t.input.offer
    let spent := t.intrinsic + (tr.costs t.input.env).sum
    GasFees.refund o u = min u.counter (spent/5) ∧
    t.observed.gas + GasFees.refund o u = spent ∧
    GasFees.prepay o = GasFees.returnValue o u + GasFees.reward o u + GasFees.burned o u ∧
    t.observed.cumulative < 2^64 ∧ t.observed.cumulative + t.observed.pool = 817000 := by
  have entry := ok.admitted
  simp only [Trial.input,Trial.setup,VMStateful.Trial.admitted,Bool.and_eq_true,
    decide_eq_true_eq] at entry
  have eligible : GasFees.Eligible t.input.offer 4000101 800000 := GasFees.accepted.mp entry.2
  rw [← ok.compared]
  exact settle ok.checked eligible (intrinsic := t.intrinsic) rfl
    (prior := 17000) (limit := 817000) rfl (by decide)

structure Evidence (t : Trial) (tr : Batch) (pending final : Database) : Prop where
  calls : Follow t.input.env (project (save t.input.r)) tr t.observed.calls pending
  outcome : (if tr.tail.halt.why.success then some pending else revert pending t.input.r.next) = some final
  whole : Readback t.input.env base passiveAccount t.start t.peer tr t.input.r final
  ledger : inspect t.input.env final.journal.ledger.view = t.observed.final
  durable : VMStateful.Durable.project (inspect t.input.env final.journal.ledger.view) = t.observed.durable
  logs : (final.journal.ledger.view.logs t.input.env.p.context.transaction).map
    (tr.resolve t.input.env) = t.observed.entries.map some
  indexes : probe t.input.env final = t.observed.endState
  live : final.validRevisions = tr.revisions t.input.env t.input.r
  next : final.nextRevisionId = 1 + (tr.sites t.input.env).length

theorem Agrees.database (ok : Agrees t tr) : ∃ pending final, Evidence t tr pending final := by
  obtain ⟨sync,valid,dirty,distinct⟩ := prepared t
  let e := t.input.env
  let r := t.input.r
  have first := ok.checked.samples (r := save r) sync (validSave _ valid) dirty
  have read := ok.checked.executed distinct valid dirty sync
  have seen := inspectMatch read.visible
  obtain ⟨live,next⟩ := ok.checked.layout r
  let db := project (copyRun (save r) (tr.work e))
  let done := project (copyRun r (tr.transaction e))
  have outer : (if tr.tail.halt.why.success then some db else revert db r.next) = some done := by
    unfold done
    cases success : tr.tail.halt.why.success
    · rw [Batch.transaction,success]
      exact VMRevisions.undo valid (tr.work e)
    · rw [Batch.transaction,success]
      rfl
  refine ⟨db,done,?_,outer,read,?_,?_,?_,?_,live,next⟩
  · rw [← ok.compared]
    exact first
  · rw [← ok.compared]
    exact seen
  · rw [← ok.compared,seen]
    rfl
  · rw [← ok.compared]
    have entries : (tr.outcome t.start).logs = VMFlow.retained tr.tail.halt := by
      cases success : tr.tail.halt.why.success <;>
        simp [Batch.outcome,VMFlow.retained,success,Trial.start,initial,VMFlow.start]
    change ((project (copyRun t.input.r (tr.transaction t.input.env))).journal.ledger.view.logs _).map _ =
      (tr.logs t.input.env).map some
    rw [read.visible.parent.logs,entries]
    exact logReferences _ _
  · rw [← ok.compared]
    rfl

end Ghost.VMSiblings

#print axioms Ghost.VMSiblings.canonical
#print axioms Ghost.VMSiblings.correspondence
#print axioms Ghost.VMSiblings.replayUnique
#print axioms Ghost.VMSiblings.prepared
#print axioms Ghost.VMSiblings.Agrees.warm
#print axioms Ghost.VMSiblings.Agrees.fee
#print axioms Ghost.VMSiblings.Agrees.database
