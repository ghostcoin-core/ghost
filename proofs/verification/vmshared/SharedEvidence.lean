import SharedSeed
import SharedChecks

namespace Ghost.VMShared

open Ghost.VMFlow
open Ghost.VMStateful (Request Run inspect Durable)
open Ghost.Rollback (Reference Account View Database project)

variable {t : Trial} {tr : Run}

-- The caller, sender, separate code account, warm keys, transient words,
-- log references and revision list all come from the same three database
-- results. The only replay inputs are the programs, initial fields and cuts.
structure Verified (t : Trial) (tr : Run) (sent back last : Database) : Prop where
  stages : Readback (t.request tr) tr base t.payer t.seed sent back last
  start : inspect (t.request tr) sent.journal.ledger.view = t.observed.report.entered
  middle : inspect (t.request tr) back.journal.ledger.view = t.observed.report.exited
  final : inspect (t.request tr) last.journal.ledger.view = t.observed.report.final
  durable : Durable.project (inspect (t.request tr) last.journal.ledger.view) = t.observed.report.durable
  entry : probeFrom sent (t.request tr).p.context.sender = t.observed.entering
  returned : probeFrom back (t.request tr).p.context.sender = t.observed.returned
  endTx : probeFrom last (t.request tr).p.context.sender = t.observed.last
  logs : (last.journal.ledger.view.logs t.program.context.transaction).map
    (resolve t.program tr.last.halt) = t.observed.report.entries.map some

theorem verified (checked : Agrees t tr) : ∃ sent back last, Verified t tr sent back last := by
  obtain ⟨sent,back,last,read⟩ :=
    database checked.execution checked.single (prepared (t.request tr) t rfl)
  have enter := inspectState checked read.entry
  have returned := inspectState checked read.result
  have endTx := inspectState checked read.final.retained
  have one := inspectPayer read.entry read.ids.1
  have two := inspectPayer read.result read.ids.2.1
  have three := inspectPayer read.final.retained read.ids.2.2
  have observed := checked.observations.2
  exact ⟨sent,back,last,read,
    enter.trans (congrArg (fun x => x.report.entered) observed),
    returned.trans (congrArg (fun x => x.report.exited) observed),
    endTx.trans (congrArg (fun x => x.report.final) observed),
    (congrArg Durable.project endTx).trans (congrArg (fun x => x.report.durable) observed),
    one.trans (congrArg Output.entering observed),
    two.trans (congrArg Output.returned observed),
    three.trans (congrArg Output.last observed),
    read.final.entries.trans (congrArg (fun x => x.report.entries.map some) observed)⟩

theorem compiledJournal (seen : t ∈ observed) :
    ∃ tr sent back last, Agrees t tr ∧ Verified t tr sent back last := by
  obtain ⟨tr,ok⟩ := correspondence seen
  obtain ⟨sent,back,last,good⟩ := verified ok
  exact ⟨tr,sent,back,last,ok,good⟩

theorem codeUnchanged (seen : t ∈ observed) :
    t.observed.report.entered.child = t.observed.report.exited.child ∧
    t.observed.report.exited.child = t.observed.report.final.child ∧
    t.observed.report.durable.other = 41 ∧
    t.observed.report.durable.slots = [11,13,0] := by
  obtain ⟨tr,ok⟩ := correspondence seen
  rw [← ok.observations.2]
  have amount := (targetAddress ok).2
  refine ⟨rfl,rfl,amount,rfl⟩

theorem sharedContext (d : Request) (tr : Run) (run : Entered d) :
    (child d).value = (exchange d tr.middle).value ∧
    (child d).context.sender = (if (exchange d tr.middle).kind = .delegate then d.p.context.sender else d.a) ∧
    ((exchange d tr.middle).kind = .delegate → (child d).value = d.p.value) ∧
    ∀ l ∈ receiptLogs d.p tr.last.halt, l.address = d.a := by
  have info := callContext run (entry d) 0 tr.middle
  refine ⟨info.2.2.1,info.2.1,?_,fun l present => (emitter _ _ l present).1⟩
  intro mode
  change d.k = .delegate at mode
  rw [show (child d).value = (exchange d tr.middle).value from info.2.2.1,info.2.2.2.1,if_pos mode]

theorem scopeOwner (seen : t ∈ observed) :
    ∃ tr, Agrees t tr ∧
      t.observed.scope = ⟨addressLabel 22,(child (t.request tr)).context.sender,
        (child (t.request tr)).value,0x1031⟩ ∧
      t.observed.report.callback.call = exchange (t.request tr) tr.middle ∧
      t.observed.report.entries = receiptLogs t.program tr.last.halt := by
  obtain ⟨tr,ok⟩ := correspondence seen
  have point := congrArg Output.scope ok.observations.2.symm
  change t.observed.scope = ⟨addressLabel 22,(child (t.request tr)).context.sender,
    (child (t.request tr)).value,(t.request tr).b⟩ at point
  rw [(targetAddress ok).1] at point
  exact ⟨tr,ok,point,congrArg (fun x => x.report.callback.call) ok.observations.2.symm,
    congrArg (fun x => x.report.entries) ok.observations.2.symm⟩

theorem failedInner (seen : t ∈ observed)
    (failed : t.observed.report.callback.call.child.result ≠ .success) :
    t.observed.report.entered = t.observed.report.exited ∧
    t.observed.returned.revisions = ⟨2,[0]⟩ ∧
    t.observed.returned.payer = t.observed.entering.payer := by
  obtain ⟨tr,ok⟩ := correspondence seen
  rw [← ok.observations.2] at failed ⊢
  have no := mt (VMStateful.childCredit tr.middle).2.mpr failed
  have stopped : tr.middle.halt.why.success = false := by simpa using no
  simp only [summary,after,stopped,Bool.false_eq_true,↓reduceIte]
  exact ⟨trivial,rfl,rfl⟩

theorem failedOuter (seen : t ∈ observed) (failed : t.observed.report.status = false) :
    t.observed.last.revisions = ⟨2,[]⟩ ∧ t.observed.report.entries = [] ∧
    t.observed.report.counter = 0 ∧ t.observed.report.durable.balance = 77 ∧
    t.observed.report.durable.words = [9,7,0] ∧ t.observed.last.payer = 4000101 - GasFees.prepay t.offer := by
  obtain ⟨tr,ok⟩ := correspondence seen
  rw [← ok.observations.2] at failed ⊢
  change tr.last.halt.why.success = false at failed
  simp only [summary,usage,VMStateful.parentWorld,transfer,logDiscarded failed,failed,
    Bool.false_eq_true,↓reduceIte]
  exact ⟨rfl,trivial,trivial,rfl,rfl,rfl⟩

theorem conserved (seen : t ∈ observed) :
    ∃ tr, Agrees t tr ∧
      t.observed.report.payer + t.observed.report.beneficiary + t.observed.report.durable.balance +
        t.observed.report.durable.other + GasFees.burned t.offer (usage tr.last.halt) =
        4000101 + 29 + 77 + 41 := by
  obtain ⟨tr,ok⟩ := correspondence seen
  have fixed := (codeUnchanged seen).2.2.1
  refine ⟨tr,ok,?_⟩
  rw [fixed,← ok.observations.2]
  let d := t.request tr
  have held := ok.settled.conserved
  change payerAfter t.offer 4000101 d.p tr.last.halt + (29 + GasFees.reward t.offer (usage tr.last.halt)) +
    (77 + transfer d.p tr.last.halt) + 41 + GasFees.burned t.offer (usage tr.last.halt) = _
  dsimp only [d]
  omega

end Ghost.VMShared

#print axioms Ghost.VMShared.verified
#print axioms Ghost.VMShared.compiledJournal
#print axioms Ghost.VMShared.codeUnchanged
#print axioms Ghost.VMShared.sharedContext
#print axioms Ghost.VMShared.scopeOwner
#print axioms Ghost.VMShared.failedInner
#print axioms Ghost.VMShared.failedOuter
#print axioms Ghost.VMShared.conserved
