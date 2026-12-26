import SiblingEvidence

namespace Ghost.VMSiblings

open Ghost.VMFlow
open Ghost.Rollback (Account Reference Database)
open Ghost.VMCalls (copyRun)

variable {e : Env} {budget : Nat} {s : Machine} {w : World} {x : Turn} {tr : Batch}
  {base guest : Account} {r : Reference} {pre later : List Turn}

-- Once a scope has retained a warm slot, every later invocation sees it.
-- The first observation can include slots from the initial access list.
theorem Visit.keptSlots (v : Visit e budget s x)
    (sync : Match e.p e.b e.target base guest s.world x.peer (view r)) :
    ∀ k ∈ x.peer.warm, k ∈ (x.next e).warm := by
  intro k prior
  have hot : (view r).slots (e.b,k) = true := by
    rw [sync.peer.warm]
    exact decide_eq_true prior
  have kept := (retainedWarm r (x.work e)).slot _ hot
  rw [(v.advance sync).peer.warm] at kept
  exact of_decide_eq_true kept

theorem Verified.hotKeys (ran : Verified e budget s w tr)
    (sync : Match e.p e.b e.target base guest s.world w (view r)) :
    (∀ y ∈ tr.turns, ∀ k ∈ w.warm, k ∈ y.peer.warm) ∧
    tr.turns.Pairwise (fun a b => ∀ k ∈ (a.next e).warm, k ∈ b.peer.warm) := by
  induction ran generalizing r with
  | done => simp [Batch.turns]
  | @more _ a tail v _ ih =>
    obtain ⟨first,more⟩ := ih (v.advance sync)
    refine ⟨?_,List.pairwise_cons.mpr ⟨first,more⟩⟩
    intro y member k prior
    rcases List.mem_cons.mp member with rfl | after
    · exact prior
    · exact first y after k (v.keptSlots sync k prior)

theorem Agrees.hotKeys {t : Trial} (ok : Agrees t tr) :
    tr.turns.Pairwise (fun a b => a.child.halt.why.success →
      ∀ k ∈ a.child.halt.world.warm, k ∈ b.peer.warm) := by
  have pairs := (ok.checked.hotKeys (prepared t).1).2
  apply List.Pairwise.imp _ pairs
  intro a b step passed
  simpa only [Turn.next,nextPeer,passed,↓reduceIte] using step

-- Parent edits affect its own storage. Static and failed siblings can
-- change gas and the parent's buffer, but cannot replace the peer's data.
def Turn.passive (e : Env) (x : Turn) : Prop :=
  x.child.halt.why.success = false ∨ (x.site e).k = .static

structure SameWords (after before : World) : Prop where
  slots : after.slots = before.slots
  transient : after.transient = before.transient

theorem Visit.passive (v : Visit e budget s x) (quiet : x.passive e) :
    SameWords (x.next e) x.peer := by
  rcases quiet with failed|read
  · rw [Turn.next,(failure _ _ _ failed).1]
    exact ⟨rfl,rfl⟩
  · obtain ⟨_,played⟩ := v.executed
    have fixed := static v.ready.front read played
    exact ⟨fixed.1,fixed.2.1⟩

theorem Verified.passive (ran : Verified e budget s w tr)
    (quiet : ∀ y ∈ tr.turns, y.passive e) :
    SameWords tr.side w ∧ ∀ y ∈ tr.turns, SameWords y.peer w := by
  induction ran with
  | done => exact ⟨⟨rfl,rfl⟩,by simp [Batch.turns]⟩
  | @more _ a tail v _ ih =>
    rw [Batch.turns] at quiet ⊢
    have unchanged := v.passive (quiet a (by simp))
    obtain ⟨last,later⟩ := ih (fun y mem => quiet y (List.mem_cons_of_mem _ mem))
    refine ⟨⟨last.slots.trans unchanged.slots,last.transient.trans unchanged.transient⟩,?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl|next
    · exact ⟨rfl,rfl⟩
    · have same := later y next
      exact ⟨same.slots.trans unchanged.slots,same.transient.trans unchanged.transient⟩

-- Split at any visit, including one preceded by arbitrary writes.
theorem Verified.afterVisit (ran : Verified e budget s w tr)
    (atSite : tr.turns = pre ++ x :: later) (quiet : ∀ y ∈ later, y.passive e) :
    (∃ ready, Visit e budget ready x) ∧ SameWords tr.side (x.next e) ∧
      ∀ y ∈ later, SameWords y.peer (x.next e) := by
  induction ran generalizing pre with
  | done => simp [Batch.turns] at atSite
  | @more _ a tail v rest ih =>
    cases pre with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj atSite
      exact ⟨⟨_,v⟩,rest.passive quiet⟩
    | cons b before => exact ih (List.cons.inj atSite).2

-- The last successful write-capable child supplies the final persistent
-- and transient words at every key. A failed parent drops both.
theorem Readback.lastSuccess {db : Database}
    (result : Readback e base guest s w tr r db) (ran : Verified e budget s w tr)
    (atSite : tr.turns = pre ++ x :: later) (passed : x.child.halt.why.success)
    (quiet : ∀ y ∈ later, y.passive e) :
    ∃ account, db.journal.ledger.view.objects e.b = some account ∧
      (∀ k, account.storage k = if tr.tail.halt.why.success then
        readSlot (x.site e).child x.child.halt.world.slots k else readSlot (storage e.target) w.slots k) ∧
      (∀ k, db.journal.ledger.view.transient (e.b,k) = if tr.tail.halt.why.success then
        lookup k x.child.halt.world.transient else lookup k w.transient) := by
  obtain ⟨⟨_,visit⟩,last,_⟩ := ran.afterVisit atSite quiet
  have slots := last.slots
  have temp := last.transient
  simp only [Turn.next,nextPeer,passed,↓reduceIte] at slots temp
  have held := childHolds visit.ready.front visit.child
  have read : readSlot (storage e.target) tr.side.slots =
      readSlot (x.site e).child x.child.halt.world.slots := by
    rw [slots,activeRead held]
    exact storageBase rfl _
  refine ⟨_,result.visible.peer.storage,?_,?_⟩
  · intro k
    cases success : tr.tail.halt.why.success <;> simp [contract,Batch.retained,success,read]
  · intro k
    rw [result.visible.peer.transit]
    cases success : tr.tail.halt.why.success <;> simp [Batch.retained,success,temp]

-- The committed Go sample contains persistent words only. Transient
-- values are observed at EVM exit, before transaction finalization.
theorem Agrees.lastSuccess {t : Trial} (ok : Agrees t tr)
    (atSite : tr.turns = pre ++ x :: later) (passed : x.child.halt.why.success)
    (quiet : ∀ y ∈ later, y.passive t.input.env) :
    let e := t.input.env
    t.observed.durable.slots = VMStateful.keys.map (fun k =>
      if t.observed.status then readSlot (x.site e).child x.child.halt.world.slots k
      else readSlot (storage e.target) t.peer.slots k) ∧
    t.observed.final.child.temp = VMStateful.keys.map (fun k =>
      if t.observed.status then lookup k x.child.halt.world.transient
      else lookup k t.peer.transient) := by
  obtain ⟨_,_,evidence⟩ := ok.database
  obtain ⟨a,found,storageRead,tempRead⟩ :=
    evidence.whole.lastSuccess ok.checked atSite passed quiet
  have status : t.observed.status = tr.tail.halt.why.success := by rw [← ok.compared]; rfl
  dsimp only
  rw [← evidence.durable,← evidence.ledger,status]
  simp only [VMStateful.Durable.project,inspect,VMStateful.sampleFrom,found,Option.getD_some]
  exact ⟨congrArg (List.map · VMStateful.keys) (funext storageRead),
    congrArg (List.map · VMStateful.keys) (funext tempRead)⟩

end Ghost.VMSiblings

#print axioms Ghost.VMSiblings.Visit.keptSlots
#print axioms Ghost.VMSiblings.Verified.hotKeys
#print axioms Ghost.VMSiblings.Agrees.hotKeys
#print axioms Ghost.VMSiblings.Visit.passive
#print axioms Ghost.VMSiblings.Verified.passive
#print axioms Ghost.VMSiblings.Verified.afterVisit
#print axioms Ghost.VMSiblings.Readback.lastSuccess
#print axioms Ghost.VMSiblings.Agrees.lastSuccess
