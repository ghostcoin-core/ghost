import StatefulBranches

namespace Ghost.VMStateful

open Ghost.VMFlow

variable {p : Program} {s : Machine} {d : Request} {f : Frame} {budget : Nat}

-- The two dispatches immediately after CALL or STATICCALL can use the
-- actual 0/1 result as a condition. The destination is read from code.
def immediate (p : Program) (s : Machine) :=
  VMStack.numeric (VMStack.pushData p.code s.vm.pc 1)

def pushed (p : Program) (s : Machine) :=
  {s with gas := s.gas-3, vm := ⟨s.vm.pc+2,s.vm.stack ++ [immediate p s]⟩}

def jumpResult (p : Program) (s : Machine) (tail : List Nat) (flag dest : Nat) : Step :=
  let t := {s with gas := s.gas-10}
  if flag = 0 then .next {t with vm := ⟨s.vm.pc+1,tail⟩}
  else if VMStack.validDest p.code (VMStack.isInstruction p.code) dest then
    .next {t with vm := ⟨dest,tail⟩}
  else endFrame t .badJump

theorem pushOne (found : opcode p s = 96) (inside : s.vm.pc < p.code.length)
    (width : s.vm.pc+2 < 2^64) (room : s.vm.stack.length < 1024) (paid : 3 ≤ s.gas) :
    step p s = .next (pushed p s) := by
  have gate : admitted p s := by
    rw [admitted,found,VMStack.passes]
    exact ⟨rfl,Nat.zero_le _,show s.vm.stack.length ≤ 1023 by omega,rfl⟩
  have selected : step p s = ordinary p s .stack 3 := by
    unfold admitted at gate
    simp only [step,← show opcode p s = VMStack.getOp p.code s.vm.pc from rfl,gate]
    rw [found]
    rfl
  have pc : VMStack.nextPC (row 96) p.code s.vm.pc s.vm.stack = some (s.vm.pc+2) := by
    change some ((s.vm.pc+2) % 2^64) = _
    rw [Nat.mod_eq_of_lt width]
  have next : VMStack.resume p.code {} s.vm 0 =
      some ⟨s.vm.pc+2,s.vm.stack ++ [immediate p s]⟩ := by
    rw [resumed inside gate,found,pc]
    rfl
  rw [selected,ordinary,VMMemory.useGas,if_neg (Nat.not_lt_of_ge paid)]
  have noAbort : interrupted p s .stack = false := by simp [interrupted]
  simp only [noAbort,Bool.false_eq_true,↓reduceIte]
  change advance p {s with gas := s.gas-3} 0 = _
  rw [advance]
  simp only [next]
  rfl

theorem jumpIf (found : opcode p s = 87) (inside : s.vm.pc < p.code.length)
    (width : p.code.length+32 < 2^63) (quiet : p.cancelAt = none)
    {tail : List Nat} {flag dest : Nat} (shape : s.vm.stack = (tail ++ [flag]) ++ [dest])
    (room : tail.length + 2 ≤ 1024) (paid : 10 ≤ s.gas) :
    step p s = jumpResult p s tail flag dest := by
  have gate : admitted p s := by
    rw [admitted,found,VMStack.passes]
    refine ⟨rfl,?_,?_,rfl⟩
    · change 2 ≤ _
      simp [shape]
    · change s.vm.stack.length ≤ 1026
      simp only [shape,List.length_append,List.length_singleton]
      omega
  have selected : step p s = ordinary p s .jumpi 10 := by
    unfold admitted at gate
    simp only [step,← show opcode p s = VMStack.getOp p.code s.vm.pc from rfl,gate]
    rw [found]
    rfl
  have words : s.vm.stack = tail ++ [dest,flag].reverse := by
    rw [shape,List.append_assoc]; rfl
  have second : VMMemory.back s.vm.stack 1 = flag := readOperand _ _ words (by simp : 1 < [dest,flag].length)
  have first : VMMemory.back s.vm.stack 0 = dest := readOperand _ _ words (by simp : 0 < [dest,flag].length)
  have noAbort : interrupted p s .jumpi = false := by rw [interrupted,quiet]; rfl
  rw [selected,ordinary,VMMemory.useGas,if_neg (Nat.not_lt_of_ge paid)]
  simp only [noAbort,Bool.false_eq_true,↓reduceIte]
  change advance p {s with gas := s.gas-10} 0 = _
  rw [advance,jumpResult]
  by_cases zero : flag = 0
  · have resume := skipTarget inside gate width found (second.trans zero) 0
    have keep : s.vm.stack.take (s.vm.stack.length-2) = tail := by simp [words]
    rw [keep] at resume
    simp only [resume,if_pos zero]
  · have branch : branches p s := Or.inr ⟨by rw [found]; rfl,by rw [second]; exact zero⟩
    have resume := taken inside gate branch 0
    have pop : VMStack.execute s.vm.stack
        (VMStack.word (row (opcode p s)) p.code s.vm 0) (row (opcode p s)).accesses = tail := by
      rw [found,shape]
      change VMStack.nodeAccess (VMStack.nodeAccess ((tail ++ [flag]) ++ [dest]) 0 .pop) 0 .pop = tail
      rw [popOne,popOne]
    simp only [first,pop] at resume
    simp only [resume,if_neg zero]
    cases valid : VMStack.validDest p.code (VMStack.isInstruction p.code) dest <;> rfl

def callerTail (d : Request) :=
  d.s.vm.stack.take (d.s.vm.stack.length - VMCalls.arity d.k)

theorem tailRoom (profile : Profile d.p) (ok : Valid d.p budget d.s) :
    (callerTail d).length + 2 ≤ 1024 := by
  have bounded : d.s.vm.stack.length ≤ 1024 := (VMStack.reachable profile.width ok.path).bounded
  have args : 6 ≤ VMCalls.arity d.k := by cases d.k <;> decide
  rw [callerTail,List.length_take]
  omega

theorem flagBranch (profile : Profile d.p) (ok : Valid d.p budget d.s)
    (quiet : d.p.cancelAt = none) (found : opcode d.p (resume d f) = 96)
    (jump : opcode d.p (pushed d.p (resume d f)) = 87)
    (inside : (resume d f).vm.pc + 2 < d.p.code.length) (paid : 13 ≤ (resume d f).gas) :
    let s := resume d f
    let t := pushed d.p s
    step d.p s = .next t ∧ step d.p t = jumpResult d.p t (callerTail d)
      (if f.halt.why.success then 1 else 0) (immediate d.p s) := by
  let s := resume d f
  have stack : s.vm.stack = callerTail d ++ [if f.halt.why.success then 1 else 0] := by
    rw [← (parentResult d f).1]
    rfl
  have room := tailRoom profile ok
  have width := profile.width
  have entry : s.vm.pc + 2 < d.p.code.length := inside
  have enough : 13 ≤ s.gas := paid
  have limited : s.vm.stack.length < 1024 := by
    rw [stack,List.length_append,List.length_singleton]
    omega
  refine ⟨pushOne found (by omega) (by omega) limited (by omega),
    jumpIf jump inside width quiet ?_ room ?_⟩
  · exact congrArg (· ++ [immediate d.p s]) stack
  · change 10 ≤ s.gas - 3
    omega

def selectedEnd (p : Program) (s : Machine) (tail : List Nat) (success : Bool) :=
  let dest := immediate p s
  let result := {s with gas := s.gas-13}
  if success && !VMStack.validDest p.code (VMStack.isInstruction p.code) dest then
    endFrame result .badJump
  else .next {result with vm := ⟨if success then dest else s.vm.pc+3,tail⟩}

theorem branchEnd (p : Program) (s : Machine) (tail : List Nat) (success : Bool) :
    jumpResult p (pushed p s) tail (if success then 1 else 0) (immediate p s) =
      selectedEnd p s tail success := by
  cases success <;> cases target : VMStack.validDest p.code (VMStack.isInstruction p.code) (immediate p s) <;>
    simp [jumpResult,selectedEnd,target,pushed,Nat.sub_sub] <;> rfl

theorem continuation {tr : Run} (profile : Profile d.p) (checked : Checked d budget tr)
    (quiet : d.p.cancelAt = none) (found : opcode d.p (resume d tr.middle) = 96)
    (jump : opcode d.p (pushed d.p (resume d tr.middle)) = 87) (paid : 13 ≤ (resume d tr.middle).gas) :
    let s := resume d tr.middle
    step d.p s = .next (pushed d.p s) ∧
    step d.p (pushed d.p s) = selectedEnd d.p s (callerTail d) tr.middle.halt.why.success := by
  have inside : (resume d tr.middle).vm.pc + 2 < d.p.code.length := by
    apply Nat.lt_of_not_ge
    intro outside
    have null := VMStack.outsideStop d.p.code _ outside
    change VMStack.getOp d.p.code ((resume d tr.middle).vm.pc + 2) = 87 at jump
    rw [null] at jump
    contradiction
  obtain ⟨first,second⟩ := flagBranch profile (prior checked) quiet found jump inside paid
  exact ⟨first,second.trans (branchEnd _ _ _ _)⟩

end Ghost.VMStateful

#print axioms Ghost.VMStateful.pushOne
#print axioms Ghost.VMStateful.jumpIf
#print axioms Ghost.VMStateful.tailRoom
#print axioms Ghost.VMStateful.flagBranch
#print axioms Ghost.VMStateful.branchEnd
#print axioms Ghost.VMStateful.continuation
