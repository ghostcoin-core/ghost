import FlowWorld

namespace Ghost.VMFlow

def opcode (p : Program) (s : Machine) := VMStack.getOp p.code s.vm.pc

def admitted (p : Program) (s : Machine) :=
  VMStack.nodeGate (row (opcode p s)) {} s.vm.stack.length = .execute

def branches (p : Program) (s : Machine) :=
  let h := (row (opcode p s)).handler
  h = .jump ∨ (h = .jumpi ∧ VMMemory.back s.vm.stack 1 ≠ 0)

def destination (p : Program) (d : Nat) :=
  d < 2^64 ∧ d < p.code.length ∧ VMStack.getOp p.code d = 91 ∧ VMStack.Boundary p.code 0 d

def badTarget (p : Program) (s : Machine) :=
  branches p s ∧ ¬destination p (VMMemory.back s.vm.stack 0)

variable {p : Program} {s : Machine} {value : Nat}

theorem index (p : Program) (s : Machine) : opcode p s < 256 :=
  VMStack.byteFetched p.code s.vm.pc

theorem resumed (inside : s.vm.pc < p.code.length) (gate : admitted p s) (v : Nat) :
    VMStack.resume p.code {} s.vm v =
      (VMStack.nextPC (row (opcode p s)) p.code s.vm.pc s.vm.stack).map fun pc =>
        ⟨pc,VMStack.execute s.vm.stack (VMStack.word (row (opcode p s)) p.code s.vm v)
          (row (opcode p s)).accesses⟩ := by
  have found := (handler (index p s)).2
  unfold admitted opcode at *
  simp [VMStack.resume,Nat.not_le_of_gt inside,found,gate]

theorem taken (inside : s.vm.pc < p.code.length) (gate : admitted p s)
    (branch : branches p s) (v : Nat) :
    let d := VMMemory.back s.vm.stack 0
    let r := row (opcode p s)
    VMStack.resume p.code {} s.vm v =
      if VMStack.validDest p.code (VMStack.isInstruction p.code) d then
        some ⟨d,VMStack.execute s.vm.stack (VMStack.word r p.code s.vm v) r.accesses⟩ else none := by
  rw [resumed inside gate]
  rcases branch with jump | ⟨jump,nonzero⟩
  · simp only [VMStack.nextPC,jump,VMStack.packedBranch,VMStack.jumpTaken,VMMemory.back,Nat.sub_zero]
    split <;> rfl
  · simp only [VMMemory.back,show s.vm.stack.length-1-1 = s.vm.stack.length-2 by omega] at nonzero
    simp only [VMStack.nextPC,jump,decide_eq_true nonzero,
      VMStack.packedBranch,VMStack.jumpTaken,VMMemory.back,Nat.sub_zero]
    split <;> rfl

theorem rejectedJump (inside : s.vm.pc < p.code.length) (gate : admitted p s)
    (normal : proceeds (row (opcode p s)).handler) (v : Nat) :
    VMStack.resume p.code {} s.vm v = none ↔ badTarget p s := by
  by_cases branch : branches p s
  · rw [taken inside gate branch]
    rw [badTarget,and_iff_right branch,destination,← VMStack.destination]
    split <;> simp_all
  · simp only [badTarget,branch,false_and,iff_false]
    rw [resumed inside gate]
    unfold branches at branch
    cases h : (row (opcode p s)).handler <;> simp [proceeds,linear,h] at normal branch <;>
      simp [VMStack.nextPC,h]
    simp only [VMMemory.back,show s.vm.stack.length-1-1 = s.vm.stack.length-2 by omega] at branch
    simp [VMStack.branch,branch]

theorem targetExact (inside : s.vm.pc < p.code.length) (gate : admitted p s)
    (branch : branches p s) {next : VMStack.State}
    (progress : VMStack.resume p.code {} s.vm value = some next) :
    next.pc = VMMemory.back s.vm.stack 0 ∧ destination p next.pc := by
  rw [taken inside gate branch] at progress
  split at progress
  next ok =>
    cases Option.some.inj progress
    exact ⟨rfl,(VMStack.destination _ _).mp ok⟩
  · contradiction

theorem skipTarget (inside : s.vm.pc < p.code.length) (gate : admitted p s)
    (size : p.code.length+32 < 2^63) (op : opcode p s = 87)
    (zero : VMMemory.back s.vm.stack 1 = 0) (v : Nat) :
    VMStack.resume p.code {} s.vm v =
      some ⟨s.vm.pc+1,s.vm.stack.take (s.vm.stack.length-2)⟩ := by
  have kind := jumps.2.2.2.2.1
  have access := jumps.2.2.2.2.2.1
  simp only [VMMemory.back,show s.vm.stack.length-1-1 = s.vm.stack.length-2 by omega] at zero
  rw [resumed inside gate]
  simp [VMStack.nextPC,op,kind,zero,VMStack.packedBranch,
    VMStack.notTaken p.code s.vm.pc _ (show s.vm.pc+1 < 2^64 by omega),
    access,VMStack.execute,VMStack.nodeAccess,List.take_take]
  congr 1 <;> omega

theorem jumpPayload {pos : Nat} (start : VMStack.Boundary p.code 0 pos)
    (later : pos < VMMemory.back s.vm.stack 0)
    (payload : VMMemory.back s.vm.stack 0 < VMStack.advance p.code pos)
    (inside : s.vm.pc < p.code.length) (gate : admitted p s)
    (branch : branches p s) (v : Nat) :
    VMStack.resume p.code {} s.vm v = none := by
  rw [taken inside gate branch]
  simp [VMStack.noPayload start later payload]

end Ghost.VMFlow

#print axioms Ghost.VMFlow.index
#print axioms Ghost.VMFlow.resumed
#print axioms Ghost.VMFlow.taken
#print axioms Ghost.VMFlow.rejectedJump
#print axioms Ghost.VMFlow.targetExact
#print axioms Ghost.VMFlow.skipTarget
#print axioms Ghost.VMFlow.jumpPayload
