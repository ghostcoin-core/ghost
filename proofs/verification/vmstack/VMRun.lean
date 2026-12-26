import VMBranch

namespace Ghost.VMStack

structure State where
  pc : Nat := 0
  stack : Data := []
  deriving DecidableEq, Repr

def word (r : Row) (code : List UInt8) (s : State) (observed : Word) : Word :=
  match r.handler with
  | .push n => numeric (pushData code s.pc n)
  | _ => if r.code = 88 then s.pc else observed

-- A continuing instruction in a single frame. The surrounding VM can
-- also halt on gas, memory, host or other errors. These transitions
-- model only those steps on which execution continues in this frame.
def resume (code : List UInt8) (f : Frame) (s : State) (observed : Word) : Option State :=
  if s.pc ≥ code.length then none else
    match table[getOp code s.pc]? with
    | none => none
    | some r =>
      if nodeGate r f s.stack.length = .execute then
        (nextPC r code s.pc s.stack).map (fun pc =>
          ⟨pc,execute s.stack (word r code s observed) r.accesses⟩)
      else none

structure Invariant (code : List UInt8) (s : State) : Prop where
  start : Boundary code 0 s.pc
  pc : s.pc ≤ code.length+32
  bounded : s.stack.length ≤ limit

inductive Reachable (code : List UInt8) : State → Prop
  | initial : Reachable code {}
  | step {s out : State} {f : Frame} {v : Word} (previous : Reachable code s)
      (success : resume code f s v = some out) : Reachable code out

variable {code : List UInt8} {s out : State} {f : Frame} {v : Word}

theorem initial (code : List UInt8) : Invariant code {} :=
  ⟨.here _,Nat.zero_le _,Nat.zero_le _⟩

theorem beyond (f : Frame) (v : Word) (endCode : code.length ≤ s.pc) :
    resume code f s v = none ∧ getOp code s.pc = 0 :=
  ⟨by simp [resume,endCode],outsideStop _ _ endCode⟩

theorem entry (step : resume code f s v = some out) :
    s.pc < code.length ∧ ∃ r, table[getOp code s.pc]? = some r ∧
      nodeGate r f s.stack.length = .execute ∧ nextPC r code s.pc s.stack = some out.pc ∧
      out.stack = execute s.stack (word r code s v) r.accesses := by
  unfold resume at step
  split at step
  · contradiction
  next inside =>
    refine ⟨by omega,?_⟩
    cases selected : table[getOp code s.pc]? with
    | none => simp [selected] at step
    | some r =>
      simp only [selected] at step
      split at step
      next gate =>
        obtain ⟨pc,next,rfl⟩ := Option.map_eq_some_iff.mp step
        exact ⟨r,rfl,gate,next,rfl⟩
      · contradiction

theorem continued (size : code.length+32 < 2^63) (ok : Invariant code s)
    (step : resume code f s v = some out) : Invariant code out := by
  obtain ⟨inside,r,lookup,gate,next,stack⟩ := entry step
  obtain ⟨start,bound,_⟩ := aligned lookup inside size ok.start s.stack next
  have access := (instruction (word r code s v) lookup ok.bounded gate).2
  exact ⟨start,bound,by rw [stack]; exact access.bound⟩

theorem reachable (size : code.length+32 < 2^63) (path : Reachable code s) :
    Invariant code s := by
  induction path with
  | initial => exact initial _
  | step _ progress ih => exact continued size ih progress

theorem eachStep (size : code.length+32 < 2^63) (path : Reachable code s)
    (step : resume code f s v = some out) :
    Invariant code out ∧ ∃ r, table[getOp code s.pc]? = some r ∧
      Permitted r s.stack (word r code s v) ∧
      out.stack.length = s.stack.length - r.declared.take + r.declared.give := by
  have ok := reachable size path
  obtain ⟨_,r,lookup,gate,_,stack⟩ := entry step
  have access := (instruction (word r code s v) lookup ok.bounded gate).2
  exact ⟨continued size ok step,r,lookup,access,by rw [stack]; exact access.depth⟩

theorem dispatchPrefix (size : code.length+32 < 2^63) (path : Reachable code s)
    {r : Row} (lookup : table[getOp code s.pc]? = some r)
    (gate : nodeGate r f s.stack.length = .execute) (v : Word)
    (xs ys : List Access) (front : r.accesses = xs ++ ys) :
    safe s.stack v xs ∧ safe (execute s.stack v xs) v ys := by
  have ok := (instruction v lookup (reachable size path).bounded gate).2.steps
  rw [front] at ok
  exact safePrefix _ _ _ _ ok

theorem leavesFrame {r : Row} (lookup : table[getOp code s.pc]? = some r)
    (exit : r.handler = .invalid ∨ r.handler = .halt ∨ r.handler = .revert) (v : Word) :
    resume code f s v = none := by
  rcases exit with h|h|h <;> simp [resume,lookup,nextPC,h]

end Ghost.VMStack

#print axioms Ghost.VMStack.initial
#print axioms Ghost.VMStack.beyond
#print axioms Ghost.VMStack.entry
#print axioms Ghost.VMStack.continued
#print axioms Ghost.VMStack.reachable
#print axioms Ghost.VMStack.eachStep
#print axioms Ghost.VMStack.dispatchPrefix
#print axioms Ghost.VMStack.leavesFrame
