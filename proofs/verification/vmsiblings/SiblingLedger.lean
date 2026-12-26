import SiblingFrame

namespace Ghost.VMSiblings

open Ghost.VMFlow
open Ghost.VMStateful (Request Frame TargetState Local Other isolate otherWork active childCredit)
open Ghost.VMCalls (Work copyRun save warm)
open Ghost.Rollback (Reference Account View project)

-- Only the committed storage selects the default value for an unfocused
-- key. Reusing the target for another input does not change that baseline.
def storage (target : TargetState) : Program := {code := [],initial := target.initial}

theorem storageBase {p q : Program} (same : p.initial = q.initial) (xs : List Slot) :
    readSlot p xs = readSlot q xs := by
  funext key
  simp only [readSlot,focus,same]

structure Match (p : Program) (b : Nat) (t : TargetState) (base guest : Account)
    (s w : World) (v : View) : Prop where
  parent : Mirror p p.context.address base s v
  peer : Local (storage t) b guest w v

-- No transfer is needed for the two existing nonempty accounts in the
-- zero-value profile. Dispatch and the child's exit still select the scope.
def effects (d : Request) (f : Frame) : Work :=
  VMCalls.effects d.site.args (route d.p d.site) (childResult f.halt) .skip f.body

variable {d : Request} {budget : Nat} {w : World} {f : Frame} {r : Reference}
  {base guest : Account}

theorem ordinary (free : d.value = 0) (f : Frame) (base guest : Account) :
    VMStateful.nested d base guest f = effects d f := by
  rw [VMStateful.nested,VMStateful.deliver,if_pos free]
  rfl

theorem dispatch (run : d.Entered) (free : d.value = 0) (r : Reference) (f : Frame) :
    let before := warm r d.site.args
    let attempted := copyRun (save before) f.body
    copyRun r (effects d f) = if f.halt.why.success then attempted
      else VMRevisions.restore before attempted.next := by
  rw [← ordinary free f {} {}]
  cases success : f.halt.why.success with
  | true =>
    rw [VMStateful.passedView run success,VMStateful.enterLedger,VMStateful.deliver,if_pos free]
    rfl
  | false =>
    have err := mt (childCredit f).2.mp (by simp [success])
    simp only [VMStateful.nested,run.entered,VMCalls.effects,VMCalls.snapshots,VMCalls.rollback,
      decide_eq_true err,VMStateful.deliver,free,↓reduceIte]
    rfl

theorem markedPeer (peer : Local (storage d.storage) d.b guest w (view r)) :
    Local (storage d.storage) d.b guest w (view (warm r d.site.args)) := by
  apply peer.preserve
  unfold view
  rw [VMCalls.warmView]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩

theorem enter (front : Front w.slots)
    (sync : Match d.p d.b d.storage base guest d.s.world w (view r)) :
    Mirror d.child d.b guest (startChild d w).world (view (save (warm r d.site.args))) := by
  have seen := markedPeer (d := d) sync.peer
  have parent := mirrorAddress sync.parent d.b
  refine ⟨?_,seen.warm,seen.transit,parent.counter,parent.logs,parent.size,parent.addresses⟩
  have eq : readSlot d.child w.slots = readSlot (storage d.storage) w.slots := storageBase rfl _
  change (view (warm r d.site.args)).objects d.b = _
  rw [seen.storage]
  simp only [contract,startChild,packedRead front,eq]

theorem exitChild (ok : Ready d.p budget d.s w) (run : d.Entered)
    (child : Done d budget w f) (success : f.halt.why.success)
    (sync : Match d.p d.b d.storage base guest d.s.world w (view r)) :
    Match d.p d.b d.storage base guest (nextParent d w f) (nextPeer d w f)
      (view (copyRun (save (warm r d.site.args)) f.body)) := by
  have heard := child.mirror (enter (d := d) ok.front sync) success
  have before : Local d.p d.a base d.marked (view (save (warm r d.site.args))) :=
    isolate (mirrorAddress sync.parent d.b)
  have caller := before.preserve (otherWork _ (Ne.symm run.distinct) child.edits)
  have held := childHolds ok.front child
  have front : Front (callerSlots d w) := (unpack ok.parked).1
  simp only [nextParent,nextPeer,success,↓reduceIte]
  refine ⟨⟨?_,caller.warm,caller.transit,heard.counter,heard.logs,heard.size,heard.addresses⟩,
    ⟨?_,heard.warm,heard.transit⟩⟩
  · change _ = some (contract d.p base _)
    rw [show d.p.context.address = d.a from rfl,caller.storage]
    simp only [contract,packedRead front]
    rw [callerSlots,activeRead ok.parked]
    rfl
  · rw [heard.storage]
    have eq : readSlot d.child f.halt.world.slots =
        readSlot (storage d.storage) f.halt.world.slots := storageBase rfl _
    simp only [contract,activeRead held,eq]

theorem returned (ok : Ready d.p budget d.s w) (run : d.Entered) (free : d.value = 0)
    (child : Done d budget w f)
    (sync : Match d.p d.b d.storage base guest d.s.world w (view r)) :
    Match d.p d.b d.storage base guest (again d w f).world (nextPeer d w f)
      (view (copyRun r (effects d f))) := by
  rw [dispatch run free]
  split
  · exact exitChild ok run child (by assumption) sync
  next failed =>
    simp only [again,nextParent,nextPeer,if_neg failed]
    exact ⟨mirrorAddress sync.parent d.b,markedPeer (d := d) sync.peer⟩

end Ghost.VMSiblings

#print axioms Ghost.VMSiblings.storageBase
#print axioms Ghost.VMSiblings.ordinary
#print axioms Ghost.VMSiblings.dispatch
#print axioms Ghost.VMSiblings.markedPeer
#print axioms Ghost.VMSiblings.enter
#print axioms Ghost.VMSiblings.exitChild
#print axioms Ghost.VMSiblings.returned
