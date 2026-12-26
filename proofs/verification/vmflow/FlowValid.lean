import FlowBranch

namespace Ghost.VMFlow

open Ghost.VMCalls (CounterInvariant afterDebit)

structure Valid (p : Program) (budget : Nat) (s : Machine) : Prop where
  path : VMStack.Reachable p.code s.vm
  aligned : VMMemory.Ready s.mem
  backing : s.bytes.length = s.mem.bytes
  funded : CounterInvariant budget s.gas s.world.counter (cells s.world.slots)

def Reason.success : Reason → Bool
  | .stop | .returned | .released _ => true
  | _ => false

structure Known (budget : Nat) (h : Halt) : Prop where
  supported : h.why ≠ .unsupported
  credit : h.why ≠ .counterGuard
  final : h.why.success → CounterInvariant budget h.gas h.world.counter (cells h.world.slots)

def Proper (p : Program) (budget : Nat) (s : Machine) : Step → Prop
  | .next t => Valid p budget t ∧ t.gas < s.gas ∧ ∃ value, VMStack.resume p.code {} s.vm value = some t.vm
  | .halt h => h.gas ≤ s.gas ∧ Known budget h ∧ (h.why = .badJump → badTarget p s)

structure Admitted (p : Program) (budget : Nat) (s : Machine) : Prop extends Valid p budget s where
  inside : s.vm.pc < p.code.length
  gate : admitted p s
  proceed : proceeds (row (opcode p s)).handler

variable {p : Program} {budget fee : Nat} {s t : Machine}

theorem beginFrame (p : Program) (gas : Nat) (width : gas < 2^63) : Valid p gas (start p gas) :=
  ⟨.initial,VMMemory.newReady,rfl,⟨width,Nat.le_refl 0,by simp [start,cells,VMCalls.credits,VMCalls.reserves]⟩⟩

theorem Valid.gasBound (ok : Valid p budget s) :
    s.gas ≤ budget ∧ s.gas < VMMemory.modulus := by
  have width := ok.funded.width
  have paid := ok.funded.paid
  unfold VMMemory.modulus
  omega

theorem failed (p : Program) (budget : Nat) (s : Machine) (world : World) {why : Reason}
    (fault : why = .invalid ∨ why = .overflow ∨ why = .underflow ∨ why = .gasOverflow ∨ why = .noGas) :
    Proper p budget s (endFrame {s with world} why) := by
  rcases fault with rfl|rfl|rfl|rfl|rfl <;> simp [Proper,endFrame] <;>
    exact ⟨by simp,by simp,by simp [Reason.success]⟩

theorem noGas (p : Program) (budget : Nat) (s : Machine) :
    Proper p budget s (endFrame s .noGas) := failed p budget s s.world (by simp)

theorem stop (ok : Valid p budget s) :
    Proper p budget s (endFrame s .stop) :=
  ⟨Nat.le_refl _,⟨by simp,by simp,fun _ => ok.funded⟩,by simp⟩

-- Even if no gas remains, a fetch at or beyond the end of the code
-- resolves to STOP and does not ask for another stack word.
theorem implicitStop (ok : Valid p budget s) (width : p.code.length+32 < 2^63)
    (past : p.code.length ≤ s.vm.pc) : step p s = endFrame s .stop := by
  have room := (VMStack.reachable width ok.path).bounded
  have gate : VMStack.nodeGate (row 0) {} s.vm.stack.length = .execute := by
    simp [VMStack.nodeGate,VMStack.blocked,VMStack.maximum,stopTag.2,room]
  simp [step,VMStack.outsideStop p.code s.vm.pc past,gate,stopTag.1,execute]

theorem advanceWith (frame : Admitted p budget s) (v : Nat)
    (same : t.vm = s.vm) (less : t.gas < s.gas)
    (ready : VMMemory.Ready t.mem) (backing : t.bytes.length = t.mem.bytes)
    (updated : CounterInvariant budget t.gas t.world.counter (cells t.world.slots)) :
    Proper p budget s (advance p t v) := by
  unfold advance
  rw [same]
  cases progress : VMStack.resume p.code {} s.vm v with
  | some out =>
    exact ⟨⟨.step frame.path progress,ready,backing,updated⟩,less,⟨v,progress⟩⟩
  | none =>
    have bad := (rejectedJump frame.inside frame.gate frame.proceed v).mp progress
    exact ⟨Nat.le_of_lt less,⟨by simp,by simp,by simp [Reason.success]⟩,fun _ => bad⟩

theorem flatStep (frame : Admitted p budget s) (op : Flat) (positive : 0 < fee) :
    Proper p budget s (ordinary p s op fee) := by
  unfold ordinary
  cases used : VMMemory.useGas s.gas fee with
  | none => exact noGas p budget s
  | some g =>
    obtain ⟨paid,rfl⟩ := VMMemory.paid.mp used
    have bound := afterDebit frame.funded (Nat.sub_le s.gas fee)
    simp only
    split
    · exact ⟨Nat.sub_le _ _,⟨by simp,by simp,fun _ => bound⟩,by simp⟩
    · refine advanceWith frame _ rfl (show s.gas-fee < s.gas by omega) frame.aligned frame.backing ?_
      unfold flatWorld
      split <;> exact bound

theorem loadStep (frame : Admitted p budget s) :
    Proper p budget s (loadSlot p s) := by
  let key := VMMemory.back s.vm.stack 0
  let cost := if key ∈ s.world.warm then VMCalls.warmRead else VMCalls.coldLoad
  have positive : 0 < cost := by unfold cost; split <;> decide
  unfold loadSlot
  simp only
  split
  · exact noGas p budget s
  next g used =>
    have pay : VMMemory.useGas s.gas cost = some g := used
    obtain ⟨paid,rfl⟩ := VMMemory.paid.mp pay
    exact advanceWith frame _ rfl (show s.gas-cost < s.gas by omega)
      frame.aligned frame.backing (afterDebit frame.funded (Nat.sub_le s.gas cost))

theorem inspectStep (frame : Admitted p budget s) (q : Query) :
    Proper p budget s (inspectAccount p s q) := by
  let cost := addressPrice s.world (owner s)
  have positive : 0 < cost := by unfold cost addressPrice; split <;> decide
  simp only [inspectAccount]
  split
  · exact noGas p budget s
  next g used =>
    have pay : VMMemory.useGas s.gas cost = some g := used
    obtain ⟨paid,rfl⟩ := VMMemory.paid.mp pay
    exact advanceWith frame _ rfl (show s.gas-cost < s.gas by omega)
      frame.aligned frame.backing (afterDebit frame.funded (Nat.sub_le s.gas cost))

theorem powerProgress (frame : Admitted p budget s) :
    Proper p budget s (exponentiate p s) := by
  let ex := VMMemory.back s.vm.stack 1
  have minimum := (expTariff ex).2.2.2.2.1
  simp only [exponentiate]
  split
  · exact noGas p budget s
  next g used =>
    have pay : VMMemory.useGas s.gas (expPrice ex) = some g := used
    obtain ⟨paid,rfl⟩ := VMMemory.paid.mp pay
    exact advanceWith frame _ rfl (show s.gas-expPrice ex < s.gas by omega)
      frame.aligned frame.backing (afterDebit frame.funded (Nat.sub_le s.gas _))

end Ghost.VMFlow

#print axioms Ghost.VMFlow.beginFrame
#print axioms Ghost.VMFlow.Valid.gasBound
#print axioms Ghost.VMFlow.failed
#print axioms Ghost.VMFlow.noGas
#print axioms Ghost.VMFlow.stop
#print axioms Ghost.VMFlow.implicitStop
#print axioms Ghost.VMFlow.advanceWith
#print axioms Ghost.VMFlow.flatStep
#print axioms Ghost.VMFlow.loadStep
#print axioms Ghost.VMFlow.inspectStep
#print axioms Ghost.VMFlow.powerProgress
