import SiblingSlots

namespace Ghost.VMSiblings

open Ghost.VMFlow
open Ghost.VMStateful (Request Frame Profile Played paidCall childCredit result outcome
  resume active Holds memoryReady successLeft)
open Ghost.VMCalls (grant debit net)

structure Ready (p : Program) (budget : Nat) (s : Machine) (peer : World) : Prop where
  valid : Valid p budget s
  front : Front peer.slots
  parked : Holds peer.slots s.world.slots

def callerSlots (d : Request) (peer : World) := active peer.slots d.s.world.slots

-- CALL and STATICCALL both start with new stack, memory and return data.
-- Persistent and transient words and the access list survive prior calls.
def startChild (d : Request) (peer : World) : Machine :=
  {d.initial with world := {d.initial.world with
    slots := pack peer.slots (callerSlots d peer)
    warm := peer.warm, transient := peer.transient}}

def nextPeer (d : Request) (peer : World) (f : Frame) : World :=
  if f.halt.why.success then
    {peer with
      slots := active (callerSlots d peer) f.halt.world.slots
      warm := f.halt.world.warm, transient := f.halt.world.transient}
  else peer

def nextParent (d : Request) (peer : World) (f : Frame) : World :=
  if f.halt.why.success then
    {d.s.world with
      slots := pack (callerSlots d peer) (nextPeer d peer f).slots
      addresses := f.halt.world.addresses, counter := f.halt.world.counter, logs := f.halt.world.logs}
  else d.marked

def again (d : Request) (peer : World) (f : Frame) : Machine :=
  {resume d f with world := nextParent d peer f}

abbrev Done (d : Request) (budget : Nat) (peer : World) (f : Frame) :=
  Played d.child d.b (budget-d.hold) d.ro (startChild d peer) f

variable {d : Request} {budget : Nat} {peer : World} {f : Frame}

theorem startReady (ok : Ready d.p budget d.s peer) (run : d.Entered) :
    Valid d.child (budget-d.hold) (startChild d peer) := by
  have split : d.hold + grant d.site + net d.site = d.s.gas :=
    (VMCalls.netCost (paidCall ok.valid run)).1
  have width := ok.valid.funded.width
  exact ⟨.initial,VMMemory.newReady,rfl,priced (grant := grant d.site) ok.valid.funded
    ok.parked ok.front (Nat.lt_of_le_of_lt (Nat.sub_le _ _) width) (by omega)⟩

theorem debitCall (ok : Ready d.p budget d.s peer) (run : d.Entered) (child : Done d budget peer f) :
    (again d peer f).gas = d.hold + (usage f.halt).left ∧
    (again d peer f).gas + f.costs.sum + net d.site = d.s.gas ∧
    (again d peer f).gas + 100 ≤ d.s.gas := by
  have sum : f.costs.sum + (usage f.halt).left = grant d.site := child.charged
  have enough : VMCalls.Bounded d.site (.entered d.frame) (childResult f.halt) :=
    fun _ _ => Nat.le_of_add_left_le (Nat.le_of_eq sum)
  obtain ⟨left,spent,less,_⟩ := VMCalls.parentGas (paidCall ok.valid run) enough
    (r := result f) rfl (expanded d.s d.site)
  rw [(childCredit f).1] at left spent
  rw [show grant d.site - (usage f.halt).left = f.costs.sum by omega] at spent
  exact ⟨left,spent,less⟩

theorem childHolds (front : Front peer.slots) (child : Done d budget peer f) :
    Holds (callerSlots d peer) f.halt.world.slots :=
  child.preserved.stored _ (holds front _)

theorem readyAgain (profile : Profile d.p) (ok : Ready d.p budget d.s peer)
    (run : d.Entered) (child : Done d budget peer f) :
    Ready d.p budget (again d peer f) (nextPeer d peer f) := by
  have gate := run.gate
  rw [admitted,run.found,(invokeRow d.k).2.1] at gate
  obtain ⟨path,_,_⟩ := VMCalls.frameStep profile.width ok.valid.path run.inside
    run.found gate (outcome d f).flag
  obtain ⟨ready,size,_⟩ := memoryReady ok.valid run f
  obtain ⟨left,_,less⟩ := debitCall ok run child
  have held := childHolds ok.front child
  have front : Front (callerSlots d peer) := (unpack ok.parked).1
  refine ⟨⟨path,ready,size,?_⟩,?_,?_⟩
  · change VMCalls.CounterInvariant budget (again d peer f).gas
      (nextParent d peer f).counter (cells (nextParent d peer f).slots)
    cases success : f.halt.why.success
    · simp only [nextParent,success,Bool.false_eq_true,↓reduceIte]
      exact VMCalls.afterDebit ok.valid.funded (by omega)
    · simp only [nextParent,nextPeer,success,↓reduceIte]
      have available := ok.valid.gasBound.1
      rw [left,successLeft _ success]
      exact priced (grant := d.hold + f.halt.gas) (child.known.final success) held front ok.valid.funded.width (by omega)
  · unfold nextPeer
    split
    · exact (unpack held).1
    · exact ok.front
  · change Holds _ (nextParent d peer f).slots
    unfold nextParent
    split
    · exact holds front _
    next failed =>
      rw [nextPeer,if_neg failed]
      exact ok.parked

theorem failure (d : Request) (peer : World) (f : Frame)
    (err : f.halt.why.success = false) :
    nextPeer d peer f = peer ∧ nextParent d peer f = d.marked ∧ (outcome d f).flag = 0 := by
  simp [nextPeer,nextParent,err,(VMStateful.parentResult d f).1]

theorem static (front : Front peer.slots) (mode : d.k = .static) {n : Nat}
    (ran : VMStateful.play d.child d.b d.ro n (startChild d peer) = some f) :
    (nextPeer d peer f).slots = peer.slots ∧
    (nextPeer d peer f).transient = peer.transient ∧
    (nextParent d peer f).counter = d.s.world.counter ∧
    (nextParent d peer f).logs = d.s.world.logs := by
  have ro : d.ro = true := by simp [Request.ro,mode]
  rw [ro] at ran
  cases success : f.halt.why.success with
  | false => rw [(failure d peer f success).1,(failure d peer f success).2.1]; exact ⟨rfl,rfl,rfl,rfl⟩
  | true =>
    have fixed := VMStateful.staticPlay ran success
    simp only [nextPeer,nextParent,success,↓reduceIte,fixed.slots,fixed.temp,fixed.refund,fixed.logs]
    exact ⟨unpacked front _,rfl,rfl,rfl⟩

end Ghost.VMSiblings

#print axioms Ghost.VMSiblings.startReady
#print axioms Ghost.VMSiblings.debitCall
#print axioms Ghost.VMSiblings.childHolds
#print axioms Ghost.VMSiblings.readyAgain
#print axioms Ghost.VMSiblings.failure
#print axioms Ghost.VMSiblings.static
