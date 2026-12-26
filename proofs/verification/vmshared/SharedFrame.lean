import SharedContext

namespace Ghost.VMShared

open Ghost.VMFlow
open Ghost.VMStateful (Profile Request Frame Played result outcome childCredit successLeft)
open Ghost.VMCalls (grant debit net)

-- The parent regains the whole live state of a successful invocation.
-- A failure restores the snapshot taken after warming the code address.
def after (d : Request) (f : Frame) := if f.halt.why.success then f.halt.world else d.marked

def resume (d : Request) (f : Frame) : Machine :=
  {VMStateful.resume d f with world := after d f}

abbrev ChildDone (d : Request) (budget : Nat) (f : Frame) :=
  Played (child d) d.a (budget-d.hold) false (entry d) f

variable {d : Request} {budget : Nat} {f : Frame}

-- The grant can draw only on execution gas. The same reserve for dirty
-- keys is available on both sides of the invocation.
theorem startChild (ok : Valid d.p budget d.s) (run : Entered d) :
    Valid (child d) (budget-d.hold) (entry d) := by
  have split : d.hold + grant d.site + net d.site = d.s.gas :=
    (VMCalls.netCost (funded ok run)).1
  obtain ⟨small,clears,paid⟩ := ok.funded
  refine ⟨.initial,VMMemory.newReady,rfl,by omega,clears,?_⟩
  change _ - VMCalls.credits (cells d.s.world.slots) +
    VMCalls.reserves (cells d.s.world.slots) + grant d.site ≤ _
  change d.s.world.counter - _ + _ + _ ≤ _
  omega

theorem memoryReady (ok : Valid d.p budget d.s) (run : Entered d) (f : Frame) :
    VMMemory.Ready (resume d f).mem ∧
    (resume d f).bytes.length = (resume d f).mem.bytes ∧
    (child d).data.length = d.site.args (VMCalls.inputAt d.k+1) := by
  have paid := funded ok run
  obtain ⟨valid,larger,_⟩ := VMMemory.stepReady (VMCalls.member d.site.kind)
    paid.ready paid.width paid.charged
  have length : (expanded d.s d.site).length = (debit d.site).mem.bytes :=
    (VMMemory.resizedData d.s.bytes (debit d.site).mem.bytes).2.trans
      (Nat.max_eq_right (by rw [ok.backing]; exact larger))
  exact ⟨valid,(VMCalls.outputLength paid length (result f)).trans length,
    VMCalls.inputLength paid length⟩

theorem childDebit (ok : Valid d.p budget d.s) (run : Entered d) (child : ChildDone d budget f) :
    (resume d f).gas = d.hold + (usage f.halt).left ∧
    (resume d f).gas + f.costs.sum + net d.site = d.s.gas ∧
    (resume d f).gas + 100 ≤ d.s.gas := by
  have sum : f.costs.sum + (usage f.halt).left = grant d.site := child.charged
  have enough : VMCalls.Bounded d.site (.entered (frame d)) (childResult f.halt) :=
    fun _ _ => Nat.le_of_add_left_le (Nat.le_of_eq sum)
  obtain ⟨left,spent,less,_⟩ := VMCalls.parentGas (funded ok run) enough
    (r := result f) rfl (expanded d.s d.site)
  rw [(childCredit f).1] at left spent
  rw [show grant d.site - (usage f.halt).left = f.costs.sum by omega] at spent
  exact ⟨left,spent,less⟩

theorem counterReady (ok : Valid d.p budget d.s) (run : Entered d) (child : ChildDone d budget f) :
    VMCalls.CounterInvariant budget (resume d f).gas
      (after d f).counter (cells (after d f).slots) := by
  obtain ⟨left,_,less⟩ := childDebit ok run child
  unfold after
  split
  · next success =>
      obtain ⟨_,clears,paid⟩ := child.known.final success
      have enough := ok.gasBound.1
      rw [left,successLeft _ success]
      exact ⟨ok.funded.width,clears,by omega⟩
  · exact VMCalls.afterDebit ok.funded (by omega)

theorem resumeReady (profile : Profile d.p) (ok : Valid d.p budget d.s)
    (run : Entered d) (child : ChildDone d budget f) :
    Valid d.p budget (resume d f) ∧
    (resume d f).vm.stack.length = d.s.vm.stack.length - VMCalls.arity d.k + 1 := by
  have gate := run.gate
  rw [admitted,run.found,(invokeRow d.k).2.1] at gate
  obtain ⟨path,_,count⟩ := VMCalls.frameStep profile.width ok.path run.inside
    run.found gate (outcome d f).flag
  obtain ⟨ready,size,_⟩ := memoryReady ok run f
  exact ⟨⟨path,ready,size,counterReady ok run child⟩,count⟩

theorem retainedSlots (d : Request) (f : Frame) (key : Nat) :
    let w := (resume d f).world
    readSlot d.p w.slots key = (if f.halt.why.success then readSlot (child d) f.halt.world.slots key
      else readSlot d.p d.s.world.slots key) ∧
    w.transient = (if f.halt.why.success then f.halt.world.transient else d.s.world.transient) ∧
    w.warm = (if f.halt.why.success then f.halt.world.warm else d.s.world.warm) ∧
    w.counter = (if f.halt.why.success then f.halt.world.counter else d.s.world.counter) ∧
    w.logs = (if f.halt.why.success then f.halt.world.logs else d.s.world.logs) := by
  simp only [resume,after]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Ghost.VMShared

#print axioms Ghost.VMShared.startChild
#print axioms Ghost.VMShared.memoryReady
#print axioms Ghost.VMShared.childDebit
#print axioms Ghost.VMShared.counterReady
#print axioms Ghost.VMShared.resumeReady
#print axioms Ghost.VMShared.retainedSlots
