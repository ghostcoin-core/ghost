import CallReturn
import CallTrace
import VMRun

namespace Ghost.VMCalls

def stackRow (k : Kind) : VMStack.Row :=
  (VMStack.table[opcode k]?).getD ⟨0,⟨0,0⟩,.halt,[],[],false,false,false⟩

theorem rows (k : Kind) :
    VMStack.table[opcode k]? = some (stackRow k) ∧
    (stackRow k).declared = ⟨arity k,1⟩ ∧
    (stackRow k).accesses = List.replicate (arity k) .pop ++ [.push] ∧
    (stackRow k).handler = .next ∧ (stackRow k).code ≠ 88 := by cases k <;> decide

theorem popPush (n : Nat) (xs : VMStack.Data) (flag : Nat) :
    VMStack.execute xs flag (List.replicate n .pop ++ [.push]) =
      xs.take (xs.length - n) ++ [flag] := by
  induction n generalizing xs with
  | zero =>
    change xs ++ [flag] = _
    simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    change VMStack.execute (xs.take (xs.length-1)) flag (List.replicate n .pop ++ [.push]) = _
    rw [ih,List.length_take_of_le (by omega),List.take_take]
    rw [show min (xs.length-1-n) (xs.length-1) = xs.length-(n+1) by omega]

variable {k : Kind} {code : List UInt8} {state : VMStack.State} {f : VMStack.Frame}

theorem nextStep (inside : state.pc < code.length) (same : VMStack.getOp code state.pc = opcode k)
    (gate : VMStack.nodeGate (stackRow k) f state.stack.length = .execute) (flag : Nat) :
    VMStack.resume code f state flag =
      some ⟨(state.pc+1) % 2^64,state.stack.take (state.stack.length-arity k) ++ [flag]⟩ := by
  obtain ⟨lookup,_,access,handler,different⟩ := rows k
  simp [VMStack.resume,Nat.not_le_of_gt inside,same,lookup,gate,VMStack.nextPC,handler,
    VMStack.widthOf,VMStack.word,different,access,popPush]

theorem frameStep (size : code.length+32 < 2^63) (previous : VMStack.Reachable code state)
    (inside : state.pc < code.length) (same : VMStack.getOp code state.pc = opcode k)
    (gate : VMStack.nodeGate (stackRow k) f state.stack.length = .execute) (flag : Nat) :
    let next : VMStack.State := ⟨state.pc+1,state.stack.take (state.stack.length-arity k) ++ [flag]⟩
    VMStack.Reachable code next ∧ VMStack.Invariant code next ∧
      next.stack.length = state.stack.length - arity k + 1 := by
  have step := nextStep inside same gate flag
  rw [Nat.mod_eq_of_lt (by omega : state.pc+1 < 2^64)] at step
  have path := VMStack.Reachable.step previous step
  refine ⟨path,VMStack.reachable size path,?_⟩
  simp [List.length_take_of_le (by omega : state.stack.length-arity k ≤ state.stack.length)]

theorem returnsToFrame {s : Site} {p q : Parent} {t : Target} {x : Child}
    {mem : List UInt8} {out : Resume} (paid : Funded s)
    (chargedSize : mem.length = (debit s).mem.bytes)
    (route : dispatch s.kind p t s.args = .entered q)
    (child : FrameGas q.depth (grant s) x.left)
    (result : parentResult s mem (.entered q) x = some out)
    (size : code.length+32 < 2^63) (previous : VMStack.Reachable code state)
    (inside : state.pc < code.length) (same : VMStack.getOp code state.pc = opcode s.kind)
    (gate : VMStack.nodeGate (stackRow s.kind) f state.stack.length = .execute)
    (operands : s.args = VMMemory.back state.stack) :
    let stack := state.stack.take (state.stack.length-arity s.kind) ++ [out.flag]
    VMStack.Reachable code ⟨state.pc+1,stack⟩ ∧ stack.length ≤ 1024 ∧
      out.gas + 100 ≤ s.gas ∧ out.memory.length = mem.length ∧
      out.returnData = x.data ∧ (out.flag = 1 ↔ x.result = .success) ∧
      q.depth = p.depth+1 ∧
      (∀ i ∈ VMMemory.reads (effect s.kind), state.stack[state.stack.length-i-1]? = some (s.args i)) := by
  have bounded : Bounded s (.entered q) x := fun _ _ => frameBound child
  have gas := (resumeGas paid bounded result).1
  have returned : out = finish s.kind s.args (debit s) mem (childResult x) := by
    exact (Option.some.inj result).symm
  obtain ⟨reachable,invariant,_⟩ := frameStep size previous inside same gate out.flag
  refine ⟨reachable,invariant.bounded,gas,?_,?_,?_,(nested route).1,?_⟩
  · rw [returned,outputLength paid chargedSize]
  · rw [returned]; rfl
  · rw [returned,(response s mem (childResult x)).1]
    simp [childResult]
  · intro i read
    rw [operands]
    exact (VMMemory.access (priced s.kind).1 (rows s.kind).1 gate i read).2

end Ghost.VMCalls

#print axioms Ghost.VMCalls.rows
#print axioms Ghost.VMCalls.popPush
#print axioms Ghost.VMCalls.nextStep
#print axioms Ghost.VMCalls.frameStep
#print axioms Ghost.VMCalls.returnsToFrame
