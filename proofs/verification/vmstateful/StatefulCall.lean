import StatefulFrame

namespace Ghost.VMStateful

open Ghost.VMFlow
open Ghost.VMCalls (Kind Site grant debit net amount address inputs)

-- The caller is executing its first external instruction. The target
-- code and initial balance come from the caller's account projection.
-- Only its committed storage and the transaction's initial slot list
-- are additional read inputs.
structure TargetState where
  initial : List (Nat × Nat)
  warm : List Nat

structure Request where
  p : Program
  s : Machine
  k : Kind
  storage : TargetState

namespace Request

def site (d : Request) := callSite d.p d.s d.k
def a (d : Request) := d.p.context.address
def b (d : Request) := address d.site.args
def peer (d : Request) := visible d.p d.b
def value (d : Request) := amount d.k d.site.args
def ro (d : Request) := decide (d.k = .static)
def frame (d : Request) : VMCalls.Parent := ⟨2,d.b,d.a,d.value,d.ro,false⟩
def marked (d : Request) := mark d.s.world d.b
def hold (d : Request) := (debit d.site).gas
def child (d : Request) : Program :=
  {code := d.peer.code, data := inputs d.k d.site.args (expanded d.s d.site),
   value := d.value, initial := d.storage.initial, warm := d.storage.warm,
   context := {d.p.context with address := d.b, sender := d.a, balance := d.peer.balance},
   prepared := d.marked.addresses}

def initial (d : Request) : Machine :=
  {gas := grant d.site, world :=
    {warm := d.storage.warm, addresses := d.marked.addresses,
     slots := park d.child [] d.s.world.slots, counter := d.s.world.counter, logs := d.s.world.logs}}

def runnable (d : Request) : Bool :=
  (d.k == .call || d.k == .static) && decide (d.s.vm.pc < d.p.code.length) &&
  decide (opcode d.p d.s = VMCalls.opcode d.k) &&
  decide (VMStack.nodeGate (row (opcode d.p d.s)) {} d.s.vm.stack.length = .execute) &&
  decide ((debit d.site).status = .enter) &&
  decide (d.a ≠ d.b) && decide (d.p.context.sender ≠ d.b) &&
  decide (d.b ∉ d.p.context.natives) && decide (d.b ∉ d.p.policies) &&
  (d.p.peers.lookup d.b).isSome && !d.peer.code.isEmpty &&
  decide (d.value ≤ d.p.context.balance) && decide (d.peer.balance + d.value < modulus) &&
  decide (route d.p d.site = .entered d.frame) &&
  decide (d.child.code.length+32 < 2^63) && supported d.child

structure Entered (d : Request) : Prop where
  kind : d.k = .call ∨ d.k = .static
  inside : d.s.vm.pc < d.p.code.length
  found : opcode d.p d.s = VMCalls.opcode d.k
  gate : admitted d.p d.s
  charged : (debit d.site).status = .enter
  distinct : d.a ≠ d.b
  sender : d.p.context.sender ≠ d.b
  ordinary : d.b ∉ d.p.context.natives
  unfrozen : d.b ∉ d.p.policies
  existsPeer : (d.p.peers.lookup d.b).isSome
  code : d.peer.code.isEmpty = false
  balance : d.value ≤ d.p.context.balance
  fits : d.peer.balance + d.value < modulus
  entered : route d.p d.site = .entered d.frame
  profile : Profile d.child

end Request

variable {d : Request} {budget : Nat} {f : Frame}

theorem entered (checked : d.runnable) : d.Entered := by
  simp only [Request.runnable,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k,pc⟩,op⟩,gate⟩,paid⟩,diff⟩,sender⟩,ordinary⟩,unfrozen⟩,present⟩,
    code⟩,balance⟩,fits⟩,route⟩,width⟩,support⟩ := checked
  exact ⟨k,pc,op,gate,paid,diff,sender,ordinary,unfrozen,present,by simpa using code,balance,fits,route,
    width,(supportExact _).mp support⟩

theorem paidCall (ok : Valid d.p budget d.s) (run : d.Entered) :
    VMCalls.Funded d.site := ⟨ok.aligned,ok.gasBound.2,run.charged⟩

theorem startChild (ok : Valid d.p budget d.s) (run : d.Entered) :
    Valid d.child (budget-d.hold) d.initial := by
  have split := (VMCalls.netCost (paidCall ok run)).1
  exact ⟨.initial,VMMemory.newReady,rfl,enterCounter d.child ok.funded
    (Nat.le_of_add_right_le (Nat.le_of_eq split))⟩

def result (f : Frame) := VMCalls.childResult (childResult f.halt)

def outcome (d : Request) (f : Frame) :=
  VMCalls.finish d.k d.site.args (debit d.site) (expanded d.s d.site) (result f)

def shared (d : Request) (w : World) : World :=
  {d.s.world with
    slots := park d.p d.s.world.slots (active d.s.world.slots w.slots),
    addresses := w.addresses, counter := w.counter, logs := w.logs}

def after (d : Request) (f : Frame) : World :=
  if f.halt.why.success then shared d f.halt.world else d.marked

def resume (d : Request) (f : Frame) : Machine :=
  let o := outcome d f
  {vm := ⟨d.s.vm.pc+1,d.s.vm.stack.take (d.s.vm.stack.length-VMCalls.arity d.k) ++ [o.flag]⟩,
   mem := (debit d.site).mem, gas := o.gas, bytes := o.memory, response := o.returnData,
   world := after d f}

def exchange (d : Request) (f : Frame) : Contact :=
  ⟨d.k,d.a,d.b,grant d.site,d.value,d.child.data,childResult f.halt⟩

theorem childCredit (f : Frame) :
    (result f).credit = (usage f.halt).left ∧
    ((childResult f.halt).result = .success ↔ f.halt.why.success) := by
  cases tag : f.halt.why <;>
    simp [result,VMCalls.childResult,childResult,tag,usage,Reason.exceptional,Reason.success,
      VMCalls.keepRevertGas]

theorem memoryReady (ok : Valid d.p budget d.s) (run : d.Entered) (f : Frame) :
    VMMemory.Ready (resume d f).mem ∧
    (resume d f).bytes.length = (resume d f).mem.bytes ∧
    d.child.data.length = d.site.args (VMCalls.inputAt d.k+1) := by
  have paid := paidCall ok run
  obtain ⟨valid,larger,_⟩ := VMMemory.stepReady (VMCalls.member d.site.kind)
    paid.ready paid.width paid.charged
  have length : (expanded d.s d.site).length = (debit d.site).mem.bytes :=
    (VMMemory.resizedData d.s.bytes (debit d.site).mem.bytes).2.trans
      (Nat.max_eq_right (by rw [ok.backing]; exact larger))
  exact ⟨valid,(VMCalls.outputLength paid length (result f)).trans length,
    VMCalls.inputLength paid length⟩

abbrev ChildDone (d : Request) (budget : Nat) (f : Frame) :=
  Played d.child d.b (budget-d.hold) d.ro d.initial f

theorem childDebit (ok : Valid d.p budget d.s) (run : d.Entered) (child : ChildDone d budget f) :
    (resume d f).gas = d.hold + (usage f.halt).left ∧
    (resume d f).gas + f.costs.sum + net d.site = d.s.gas ∧
    (resume d f).gas + 100 ≤ d.s.gas := by
  have sum : f.costs.sum + (usage f.halt).left = grant d.site := child.charged
  have enough : VMCalls.Bounded d.site (.entered d.frame) (childResult f.halt) :=
    fun _ _ => Nat.le_of_add_left_le (Nat.le_of_eq sum)
  obtain ⟨left,spent,less,_⟩ := VMCalls.parentGas (paidCall ok run) enough
    (r := result f) rfl (expanded d.s d.site)
  rw [(childCredit f).1] at left spent
  rw [show grant d.site - (usage f.halt).left = f.costs.sum by omega] at spent
  exact ⟨left,spent,less⟩

theorem successLeft (h : Halt) (success : h.why.success) : (usage h).left = h.gas := by
  simp [usage,Reason.exceptional,success]

theorem counterReady (ok : Valid d.p budget d.s) (run : d.Entered) (child : ChildDone d budget f) :
    VMCalls.CounterInvariant budget (resume d f).gas
      (after d f).counter (cells (after d f).slots) := by
  obtain ⟨left,_,less⟩ := childDebit ok run child
  unfold after
  split
  · next success =>
      have enough := ok.gasBound.1
      rw [left,successLeft _ success]
      exact leaveCounter d.p (child.known.final success)
        (child.preserved.stored _ (parked d.child d.s.world.slots))
        ok.funded.width (by omega)
  · exact VMCalls.afterDebit ok.funded (by omega)

theorem resumeReady (profile : Profile d.p) (ok : Valid d.p budget d.s)
    (run : d.Entered) (child : ChildDone d budget f) :
    Valid d.p budget (resume d f) ∧
    (resume d f).vm.stack.length = d.s.vm.stack.length - VMCalls.arity d.k + 1 := by
  have gate := run.gate
  rw [admitted,run.found,(invokeRow d.k).2.1] at gate
  obtain ⟨path,_,count⟩ := VMCalls.frameStep profile.width ok.path run.inside
    run.found gate (outcome d f).flag
  obtain ⟨ready,size,_⟩ := memoryReady ok run f
  exact ⟨⟨path,ready,size,counterReady ok run child⟩,count⟩

end Ghost.VMStateful

#print axioms Ghost.VMStateful.entered
#print axioms Ghost.VMStateful.paidCall
#print axioms Ghost.VMStateful.startChild
#print axioms Ghost.VMStateful.childCredit
#print axioms Ghost.VMStateful.memoryReady
#print axioms Ghost.VMStateful.childDebit
#print axioms Ghost.VMStateful.successLeft
#print axioms Ghost.VMStateful.counterReady
#print axioms Ghost.VMStateful.resumeReady
