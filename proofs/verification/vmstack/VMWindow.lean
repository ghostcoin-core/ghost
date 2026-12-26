import VMRun

namespace Ghost.VMStack

theorem lowerAccess (lower top : Data) (v : Word) {a : Access} (rank : rankOK a)
    (enough : (effect a).take ≤ top.length) :
    nodeAccess (lower ++ top) v a = lower ++ nodeAccess top v a := by
  cases a with
  | push => simp [nodeAccess]
  | pop =>
    have h : 1 ≤ top.length := enough
    rw [nodeAccess,List.length_append,Nat.add_sub_assoc h,List.take_length_add_append]
    rfl
  | peek =>
    have h : 1 ≤ top.length := enough
    rw [nodeAccess,List.length_append,Nat.add_sub_assoc h,List.set_append_right _ _ (by omega)]
    simp [nodeAccess]
  | dup n =>
    have h : n ≤ top.length := enough
    rw [nodeAccess,List.length_append,Nat.add_sub_assoc h,List.getElem?_append_right (by omega)]
    simp [nodeAccess]
  | swap n =>
    have h : n ≤ top.length := enough
    simp [rankOK] at rank
    have one : 1 ≤ top.length := by omega
    simp only [nodeAccess,List.length_append,Nat.add_sub_assoc h,Nat.add_sub_assoc one]
    rw [List.set_append_right _ _ (by omega),List.set_append_right _ _ (by omega),
        List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
    simp

-- With a sufficient operand window, adding lower words cannot affect
-- any output in the window and cannot change those lower words.
theorem lowerTrace (lower top : Data) (v : Word) {xs : List Access}
    (shape : shaped xs) (enough : (summarize xs).take ≤ top.length) :
    execute (lower ++ top) v xs = lower ++ execute top v xs := by
  induction xs generalizing top with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨rank,_,rest⟩ := shapedCons shape
    obtain ⟨now,more⟩ := (combinedDemand _ _ _).mp enough
    change execute (nodeAccess (lower ++ top) v a) v xs =
      lower ++ execute (nodeAccess top v a) v xs
    rw [lowerAccess lower top v rank now]
    exact ih _ rest (by rw [accessLength _ _ _ now]; exact more)

structure Window (r : Row) (v : Word) (before after : Data) : Prop where
  split : ∃ lower top, before = lower ++ top ∧ top.length = r.declared.take ∧
    after = lower ++ execute top v r.accesses ∧
    (execute top v r.accesses).length = r.declared.give

theorem window {r : Row} (ok : Verified r) (stack : Data) (v : Word)
    (enough : r.declared.take ≤ stack.length) :
    Window r v stack (execute stack v r.accesses) := by
  let index := stack.length - r.declared.take
  let low := stack.take index
  let top := stack.drop index
  have split : stack = low ++ top := (List.take_append_drop index stack).symm
  have width : top.length = r.declared.take := by
    rw [show top = stack.drop index by rfl,List.length_drop]
    unfold index
    omega
  have run := (tableMinimum ok).1
  have fit : top.length ≤ limit := width.symm ▸ ok.low
  refine ⟨low,top,split,width,?_,?_⟩
  · conv => lhs; rw [split]
    exact lowerTrace _ _ _ ok.shape (by rw [width,ok.exactEffect]; exact Nat.le_refl _)
  · exact (execution v ok.shape fit (by rw [width]; exact run)).2.1

theorem untouched {code : List UInt8} {s out : State} {f : Frame} {v : Word}
    (step : resume code f s v = some out) :
    ∃ r, table[getOp code s.pc]? = some r ∧
      Window r (word r code s v) s.stack out.stack := by
  obtain ⟨_,r,lookup,gate,_,stack⟩ := entry step
  refine ⟨r,lookup,?_⟩
  rw [stack]
  exact window (selected lookup).2 _ _ ((passes _ _ _).mp gate).2.1

def Words (xs : Data) := ∀ v ∈ xs, v < 256^32

theorem wordAt {xs : Data} (all : Words xs) (i : Nat) : xs[i]?.getD 0 < 256^32 := by
  cases h : xs[i]? with
  | none => exact Nat.pow_pos (by decide)
  | some x => exact all _ (List.mem_of_getElem? h)

theorem setWord {xs : Data} {x : Word} (all : Words xs) (small : x < 256^32) (i : Nat) :
    Words (xs.set i x) := by
  induction xs generalizing i with
  | nil => simp [Words]
  | cons a xs ih =>
    have tail : Words xs := fun v mem => all v (List.mem_cons_of_mem _ mem)
    have head : a < 256^32 := all a (by simp)
    cases i with
    | zero => simpa [Words] using And.intro small tail
    | succ i => simpa [Words] using And.intro head (ih tail i)

theorem appendWord {xs : Data} {x : Word} (all : Words xs) (small : x < 256^32) :
    Words (xs ++ [x]) := by
  intro v mem
  rcases List.mem_append.mp mem with left|right
  · exact all _ left
  · exact (List.mem_singleton.mp right).symm ▸ small

theorem accessWords {xs : Data} {v : Word} (all : Words xs) (small : v < 256^32) (a : Access) :
    Words (nodeAccess xs v a) := by
  cases a with
  | pop => exact fun x mem => all x (List.mem_of_mem_take mem)
  | push => exact appendWord all small
  | peek => exact setWord all small _
  | dup n => exact appendWord all (wordAt all _)
  | swap n => exact setWord (setWord all (wordAt all _) _) (wordAt all _) _

theorem traceWords {xs : Data} {v : Word} (all : Words xs) (small : v < 256^32)
    (actions : List Access) : Words (execute xs v actions) := by
  induction actions generalizing xs with
  | nil => exact all
  | cons a xs ih => exact ih (accessWords all small a)

theorem inputWord {r : Row} (ok : Verified r) {code : List UInt8} {s : State} {v : Word}
    (size : code.length+32 < 2^63) (pc : s.pc < code.length) (small : v < 256^32) :
    word r code s v < 256^32 := by
  have fits : s.pc < 256^32 := by omega
  have shape := ok.kind
  cases handler : r.handler <;> simp only [word,handler] <;> try (split <;> assumption)
  next n =>
    simp only [layout,handler,decide_eq_true_eq] at shape
    exact fitsWord _ _ _ shape.1

theorem stepWords {code : List UInt8} {s out : State} {f : Frame} {v : Word}
    (size : code.length+32 < 2^63) (all : Words s.stack) (small : v < 256^32)
    (step : resume code f s v = some out) : Words out.stack := by
  obtain ⟨inside,r,lookup,_,_,stack⟩ := entry step
  rw [stack]
  exact traceWords all (inputWord (selected lookup).2 size inside small) _

theorem pcEntry :
    table[88]? = some ⟨88,⟨0,1⟩,.next,[.push],[],false,false,false⟩ := by decide

theorem pcCopies {code : List UInt8} {s out : State} {f : Frame} {v : Word}
    (op : getOp code s.pc = 88) (step : resume code f s v = some out) :
    out.stack = s.stack ++ [s.pc] ∧ out.pc = (s.pc+1) % 2^64 := by
  obtain ⟨_,r,lookup,_,next,stack⟩ := entry step
  rw [op,pcEntry] at lookup
  cases Option.some.inj lookup
  exact ⟨stack,(Option.some.inj next).symm⟩

end Ghost.VMStack

#print axioms Ghost.VMStack.lowerAccess
#print axioms Ghost.VMStack.lowerTrace
#print axioms Ghost.VMStack.window
#print axioms Ghost.VMStack.untouched
#print axioms Ghost.VMStack.wordAt
#print axioms Ghost.VMStack.setWord
#print axioms Ghost.VMStack.appendWord
#print axioms Ghost.VMStack.accessWords
#print axioms Ghost.VMStack.traceWords
#print axioms Ghost.VMStack.inputWord
#print axioms Ghost.VMStack.stepWords
#print axioms Ghost.VMStack.pcEntry
#print axioms Ghost.VMStack.pcCopies
