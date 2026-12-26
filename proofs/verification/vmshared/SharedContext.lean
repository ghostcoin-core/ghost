import SharedTable
import StatefulFlag

namespace Ghost.VMShared

open Ghost.VMFlow
open Ghost.VMStateful (Request Profile Frame)
open Ghost.VMCalls (grant debit inputs callee)

-- Code comes from b. The live balance, committed storage, dirty slots,
-- warm keys and transient words belong to a. Only the caller and the
-- value seen by the code differ between these two kinds of invocation.
def frame (d : Request) := callee d.k (caller d.p) (target d.p d.site) d.site.args

def child (d : Request) : Program :=
  {code := d.peer.code, data := inputs d.k d.site.args (expanded d.s d.site),
   value := (frame d).value, initial := d.p.initial, warm := d.p.warm,
   context := {d.p.context with sender := (frame d).caller},
   prepared := d.marked.addresses}

def entry (d : Request) : Machine := {gas := grant d.site, world := d.marked}

def exchange (d : Request) (f : Frame) : Contact :=
  let value := if inherited d.k then d.p.value else d.site.args 2
  ⟨d.k,d.a,d.b,grant d.site,value,(child d).data,childResult f.halt⟩

def runnable (d : Request) : Bool :=
  handlers.contains (VMCalls.opcode d.k) && decide (d.s.vm.pc < d.p.code.length) &&
  decide (opcode d.p d.s = VMCalls.opcode d.k) &&
  decide (VMStack.nodeGate (row (opcode d.p d.s)) {} d.s.vm.stack.length = .execute) &&
  decide ((debit d.site).status = .enter) &&
  decide (d.a ≠ d.b) && decide (d.p.context.sender ≠ d.b) &&
  decide (d.b ∉ d.p.context.natives) && decide (d.b ∉ d.p.policies) &&
  (d.p.peers.lookup d.b).isSome && !d.peer.code.isEmpty &&
  decide (d.value ≤ d.p.context.balance+d.p.value) &&
  decide ((child d).code.length+32 < 2^63) && supported (child d)

structure Entered (d : Request) : Prop where
  kind : d.k = .callCode ∨ d.k = .delegate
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
  balance : d.value ≤ d.p.context.balance+d.p.value
  profile : Profile (child d)

variable {d : Request} {budget : Nat}

theorem handlerExact (k : VMCalls.Kind) :
    handlers.contains (VMCalls.opcode k) ↔ k = .callCode ∨ k = .delegate := by
  cases k <;> decide

theorem entered (checked : runnable d) : Entered d := by
  simp only [runnable,Bool.and_eq_true,handlerExact,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k,pc⟩,op⟩,gate⟩,paid⟩,diff⟩,sender⟩,ordinary⟩,unfrozen⟩,present⟩,
    code⟩,balance⟩,width⟩,support⟩ := checked
  exact ⟨k,pc,op,gate,paid,diff,sender,ordinary,unfrozen,present,by simpa using code,balance,
    width,(supportExact _).mp support⟩

theorem routed (run : Entered d) : route d.p d.site = .entered (frame d) := by
  have pay : (target d.p d.site).canPay = true := decide_eq_true run.balance
  have site : d.site.kind = d.k := rfl
  unfold route frame
  rw [site]
  rcases run.kind with k|k <;> rw [k] <;>
    simp [VMCalls.dispatch,VMCalls.guardCall,caller,VMCalls.callDepth,pay]

theorem codeOwner (run : Entered d) :
    d.p.peers.lookup d.b = some d.peer ∧ (child d).code = d.peer.code ∧
    (child d).context.address = d.a ∧ (frame d).self = d.a ∧
    (frame d).depth = 2 ∧ (frame d).readOnly = false ∧ (frame d).frozen = false := by
  have present := run.existsPeer
  refine ⟨?_,rfl,rfl,?_⟩
  · rw [Request.peer,visible,if_neg (show d.b ≠ d.p.context.address from Ne.symm run.distinct),if_neg (Ne.symm run.sender)]
    unfold lookupPeer
    cases peer : d.p.peers.lookup d.b <;> simp [peer] at present ⊢
  · unfold frame
    rcases run.kind with k|k <;> rw [k] <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem callContext (run : Entered d) (s : Machine) (left : Nat) (f : Frame) :
    flatWord (child d) s left (.source .address) = d.a ∧
    flatWord (child d) s left (.source .caller) =
      (if d.k = .delegate then d.p.context.sender else d.a) ∧
    flatWord (child d) s left .callValue = (exchange d f).value ∧
    (exchange d f).value = (if d.k = .delegate then d.p.value else d.site.args 2) ∧
    flatWord (child d) s left .codeSize = d.peer.code.length := by
  simp only [child,frame,exchange]
  rcases run.kind with k|k <;> rw [k] <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem sharedSlots (d : Request) (w : World) (key : Nat) :
    focus (child d) key w.slots = focus d.p key w.slots ∧
    readSlot (child d) w.slots key = readSlot d.p w.slots key ∧
    (entry d).world.slots = d.s.world.slots ∧ (entry d).world.warm = d.s.world.warm ∧
    (entry d).world.transient = d.s.world.transient ∧ (entry d).world.counter = d.s.world.counter ∧
    (entry d).world.logs = d.s.world.logs := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem funded (ok : Valid d.p budget d.s) (run : Entered d) :
    VMCalls.Funded d.site := ⟨ok.aligned,ok.gasBound.2,run.charged⟩

theorem grantSplit (ok : Valid d.p budget d.s) (run : Entered d) :
    (entry d).gas = (debit d.site).child +
      (if d.k = .callCode ∧ d.site.args 2 ≠ 0 then 2300 else 0) ∧
    (d.k = .callCode → d.site.args 2 ≠ 0 → 6800 ≤ VMCalls.net d.site) ∧
    (d.k = .delegate → d.value = 0 ∧ (entry d).gas = (debit d.site).child) := by
  have paid := funded ok run
  have gas : (entry d).gas = (debit d.site).child + VMCalls.bonus d.k d.site.args :=
    (VMCalls.grantExact paid).1
  have price : d.value ≠ 0 → 6800 ≤ VMCalls.net d.site := (VMCalls.netCost paid).2.2
  refine ⟨?_,?_,?_⟩
  · rw [gas]
    rcases run.kind with k|k <;> rw [k] <;>
      simp [VMCalls.bonus,VMCalls.amount,VMCalls.takesValue,VMCalls.stipend]
  · intro k nonzero
    apply price
    rw [Request.value,k]
    exact nonzero
  · intro k
    rw [Request.value,k,gas,k]
    simp [VMCalls.bonus,VMCalls.amount,VMCalls.takesValue]

end Ghost.VMShared

#print axioms Ghost.VMShared.handlerExact
#print axioms Ghost.VMShared.entered
#print axioms Ghost.VMShared.routed
#print axioms Ghost.VMShared.codeOwner
#print axioms Ghost.VMShared.callContext
#print axioms Ghost.VMShared.sharedSlots
#print axioms Ghost.VMShared.funded
#print axioms Ghost.VMShared.grantSplit
