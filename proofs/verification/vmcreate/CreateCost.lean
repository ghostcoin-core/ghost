import CreateHost

namespace Ghost.VMCreate

open Ghost.VMFlow

variable {p : Program} {c : Context} {s : Machine} {k : Method} {budget op : Nat} {r : Reply}

theorem rows (k : Method) :
    method k.byte = some k ∧ decode k.byte = .outside ∧
    VMStack.table[k.byte]? = some (row k.byte) ∧
    (row k.byte).declared = ⟨k.arity,1⟩ ∧
    (row k.byte).accesses = List.replicate k.arity .pop ++ [.push] ∧
    (row k.byte).handler = .next ∧ (row k.byte).code ≠ 88 ∧
    k.op ∈ VMMemory.ops ∧ VMMemory.findOp k.byte = some k.op := by
  cases k <;> decide +kernel

theorem selection (selected : method op = some k) : op = k.byte := by
  unfold method at selected
  split at selected
  · cases selected
    exact ‹op = plainOp›
  split at selected
  · cases selected
    exact ‹op = saltedOp›
  · contradiction

theorem ordinary (valid : op < 256) (no : method op = none) : decode op ≠ .outside := by
  intro outside
  have selected : op ∈ (List.range 256).filter (fun n => decode n == .outside) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr valid,by simp [outside]⟩
  rw [excluded] at selected
  simp at selected
  rcases selected with rfl|rfl <;> simp [method,plainOp,saltedOp] at no

theorem tariff (k : Method) (s : Machine) :
    let a := VMMemory.back s.vm.stack
    bill k s = 32000 + (if k = .plain then 2 else 8) * VMMemory.words (a 2) +
      VMMemory.delta s.mem (VMMemory.need a (.region 1 2)) := by
  rfl

theorem gasGate (ok : Valid p budget s) (k : Method) :
    let a := VMMemory.back s.vm.stack
    let size := VMMemory.need a (.region 1 2)
    ((charge k s).status = .enter ↔ size ≤ VMMemory.cap ∧ a 2 ≤ 49152 ∧ bill k s ≤ s.gas) ∧
    ((charge k s).status = .overflow ↔ 32000 ≤ s.gas ∧ VMMemory.modulus - 32 < size) := by
  have included := (rows k).2.2.2.2.2.2.2.1
  have correct := VMMemory.correct included ok.aligned ok.gasBound.2 (VMMemory.back s.vm.stack) {}
  exact ⟨by simpa only [VMMemory.permit,VMMemory.allowed,Method.op,decide_eq_true_eq] using
    correct.funded,correct.overflow⟩

structure Ready (k : Method) (s : Machine) : Prop where
  aligned : VMMemory.Ready (charge k s).mem
  size : (expanded k s).length = (charge k s).mem.bytes
  copied : (request k s).input =
    ((expanded k s).drop (VMMemory.back s.vm.stack 1)).take (VMMemory.back s.vm.stack 2)
  count : (request k s).input.length = VMMemory.back s.vm.stack 2
  limit : (request k s).input.length ≤ 49152
  debited : bill k s + (charge k s).gas = s.gas
  grant : reserve k s + (request k s).gas = (charge k s).gas
  lower : 32000 ≤ bill k s

theorem prepare (ok : Valid p budget s) (paid : (charge k s).status = .enter) : Ready k s := by
  let a := VMMemory.back s.vm.stack
  have included := (rows k).2.2.2.2.2.2.2.1
  obtain ⟨aligned,larger,_,cost⟩ := VMMemory.stepReady included ok.aligned ok.gasBound.2 paid
  have size : (expanded k s).length = (charge k s).mem.bytes :=
    (VMMemory.resizedData s.bytes _).2.trans (Nat.max_eq_right (by rw [ok.backing]; exact larger))
  have fit : VMCalls.Within (expanded k s) (a 1) (a 2) := by
    unfold VMCalls.Within
    rw [size]
    exact VMMemory.fitted included ok.aligned ok.gasBound.2 paid (by simp [VMMemory.spans,Method.op,a])
  obtain ⟨read,len⟩ := VMCalls.readRegion fit
  have count : (request k s).input.length = a 2 := (congrArg List.length read).trans len
  have small := ((gasGate ok k).1.mp paid).2.1
  refine ⟨aligned,size,read,count,Nat.le_trans (Nat.le_of_eq count) small,?_,?_,?_⟩
  · have exact := (VMMemory.correct included ok.aligned ok.gasBound.2 a {}).exact paid
    have zero : (charge k s).child = 0 := by unfold charge; rw [exact]; rfl
    unfold charge at zero
    rw [zero,Nat.add_zero,Nat.add_assoc] at cost
    exact (Nat.add_comm _ _).trans cost
  · change reserve k s + ((charge k s).gas - reserve k s) = _
    exact Nat.add_sub_of_le (Nat.div_le_self _ _)
  · rw [tariff]
    omega

theorem gasReturn (ok : Valid p budget s) (paid : (charge k s).status = .enter)
    (reply : host c (request k s) = some r) :
    (resumed k s r).gas + fee k s r = s.gas ∧ 32000 ≤ fee k s r ∧
    (resumed k s r).gas < s.gas ∧ (resumed k s r).response = r.buffer := by
  obtain ⟨_,_,_,_,_,cost,split,lower⟩ := prepare ok paid
  have bound := (hostRun reply).1
  refine ⟨?_,?_,?_,rfl⟩ <;> simp only [resumed,fee] <;> omega

theorem progress (ok : Valid p budget s) (inside : s.vm.pc < p.code.length)
    (gate : admitted p s) (op : opcode p s = k.byte)
    (paid : (charge k s).status = .enter) (reply : host c (request k s) = some r) :
    Proper p budget s (resumeChild p c k s r).next ∧
    Debit s.gas (resumeChild p c k s r).cost (resumeChild p c k s r).next := by
  have linear : proceeds (row (opcode p s)).handler := by rw [op,(rows k).2.2.2.2.2.1]; decide
  obtain ⟨exact,_,less,_⟩ := gasReturn ok paid reply
  have ready := prepare ok paid
  exact ⟨advanceWith ⟨ok,inside,gate,linear⟩ _ rfl less ready.aligned ready.size
    (VMCalls.afterDebit ok.funded (Nat.le_of_lt less)),paidAdvance p _ exact _⟩

theorem next (inside : s.vm.pc < p.code.length) (width : s.vm.pc+1 < 2^64)
    (gate : admitted p s) (op : opcode p s = k.byte)
    (paid : (charge k s).status = .enter) (reply : host c (request k s) = some r) :
    dispatch p c s = some (resumeChild p c k s r) ∧
    (resumeChild p c k s r).next =
      .next {resumed k s r with vm :=
        ⟨s.vm.pc+1,s.vm.stack.take (s.vm.stack.length-k.arity) ++ [r.word c]⟩} := by
  obtain ⟨found,_,_,_,ops,linear,diff,_⟩ := rows k
  constructor
  · unfold admitted at gate
    rw [op] at gate
    simp only [dispatch,op,found,gate,create,paid,reply,Option.map_some]
  · have continued := VMFlow.resumed inside gate (r.word c)
    simp only [op,VMStack.nextPC,linear,VMStack.widthOf,VMStack.word,diff,ops,VMCalls.popPush,
      Nat.mod_eq_of_lt width] at continued
    change advance p (resumed k s r) _ = _
    unfold advance
    rw [show (resumed k s r).vm = s.vm from rfl,continued]
    rfl

end Ghost.VMCreate

#print axioms Ghost.VMCreate.rows
#print axioms Ghost.VMCreate.selection
#print axioms Ghost.VMCreate.ordinary
#print axioms Ghost.VMCreate.tariff
#print axioms Ghost.VMCreate.gasGate
#print axioms Ghost.VMCreate.prepare
#print axioms Ghost.VMCreate.gasReturn
#print axioms Ghost.VMCreate.progress
#print axioms Ghost.VMCreate.next
