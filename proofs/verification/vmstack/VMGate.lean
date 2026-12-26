import VMRows
import VMData

namespace Ghost.VMStack

variable {r : Row} {f : Frame} {h : Nat}

theorem frozenFirst (banned : blocked r f) (h : Nat) :
    nodeGate r f h = .forbidden r.code := by simp [nodeGate,banned]

theorem underflow (allowed : blocked r f = false) (short : h < r.declared.take) :
    nodeGate r f h = .under h r.declared.take := by simp [nodeGate,allowed,short]

theorem interval (v : Verified r) : r.declared.take ≤ maximum r := by
  have cap := v.high
  unfold maximum
  omega

theorem overflow (v : Verified r) (allowed : blocked r f = false) (full : maximum r < h) :
    nodeGate r f h = .over h (maximum r) := by
  have enough := interval v
  simp [nodeGate,allowed,full,show ¬ h < r.declared.take by omega]

theorem addressLast (allowed : blocked r f = false) (enough : r.declared.take ≤ h)
    (fits : h ≤ maximum r) (frozen : f.frozen) (read : r.external) (denied : f.allowed = false) :
    nodeGate r f h = .forbidden r.code := by
  simp [nodeGate,allowed,Nat.not_lt_of_ge enough,Nat.not_lt_of_ge fits,frozen,read,denied]

theorem canPeek (v : Verified r) (read : r.external) (enough : r.declared.take ≤ h) :
    h - 1 < h := by
  have pos := v.peek read
  omega

theorem passes (r : Row) (f : Frame) (h : Nat) :
    nodeGate r f h = .execute ↔
      blocked r f = false ∧ r.declared.take ≤ h ∧ h ≤ maximum r ∧
        (f.frozen && r.external && !f.allowed) = false := by
  cases ban : blocked r f with
  | true => simp [nodeGate,ban]
  | false =>
    by_cases short : h < r.declared.take
    · simp [nodeGate,ban,short,Nat.not_le_of_gt short]
    · by_cases over : h > maximum r
      · simp [nodeGate,ban,short,over,Nat.not_le_of_gt over]
      · simp only [nodeGate,ban,short,over,Nat.le_of_not_lt short,Nat.le_of_not_lt over,
          Bool.false_eq_true,↓reduceIte,true_and]
        cases f.frozen && r.external && !f.allowed <;> simp

theorem depthBound (v : Verified r) (enough : r.declared.take ≤ h) :
    h ≤ maximum r ↔ result r.declared h ≤ limit := by
  have cap := v.high
  unfold maximum result
  omega

theorem tableExact (v : Verified r) (fits : h ≤ limit) :
    (checked h r.accesses).isSome = true ↔ r.declared.take ≤ h ∧ h ≤ maximum r := by
  rw [completeTrace v.shape fits,v.exactEffect]
  exact and_congr_right (fun enough => (depthBound v enough).symm)

theorem dispatchExactly (v : Verified r) (f : Frame) (fits : h ≤ limit) :
    nodeGate r f h = .execute ↔ blocked r f = false ∧
      (checked h r.accesses).isSome = true ∧ (f.frozen && r.external && !f.allowed) = false := by
  rw [passes,tableExact v fits,and_assoc]

theorem tableMinimum (v : Verified r) :
    checked r.declared.take r.accesses = some r.declared.give ∧
    ∀ h < r.declared.take, checked h r.accesses = none := by
  rw [← v.exactEffect]
  exact minimumExact v.shape (v.exactEffect.symm ▸ v.low) (v.exactEffect.symm ▸ v.high)

theorem exactMaximum (v : Verified r) :
    (checked (min limit (maximum r)) r.accesses).isSome = true ∧
    ∀ h ≤ limit, maximum r < h → checked h r.accesses = none := by
  have low := v.low
  have enough := interval v
  constructor
  · rw [tableExact v (by omega)]
    omega
  · intro h fits high
    have miss : (checked h r.accesses).isSome ≠ true :=
      fun present => (Nat.not_le_of_gt high) ((tableExact v fits).mp present).2
    simpa using miss

structure Permitted (r : Row) (stack : Data) (value : Word) : Prop where
  before : ∀ offset ∈ r.reads, offset < stack.length
  steps : safe stack value r.accesses
  depth : (execute stack value r.accesses).length = result r.declared stack.length
  bound : (execute stack value r.accesses).length ≤ limit

theorem admitted (v : Verified r) {stack : Data} (value : Word)
    (fits : stack.length ≤ limit) (gate : nodeGate r f stack.length = .execute) :
    Permitted r stack value := by
  obtain ⟨_,low,high,_⟩ := (passes _ _ _).mp gate
  have run : checked stack.length r.accesses = some (result r.declared stack.length) := by
    rw [exactDepth _ _ v.shape fits,v.exactEffect,if_pos ⟨low,(depthBound v low).mp high⟩]
  obtain ⟨indices,len,cap⟩ := execution value v.shape fits run
  exact ⟨fun i hit => Nat.lt_of_lt_of_le (v.before i hit) low,indices,len,by rw [len]; exact cap⟩

theorem instruction {code : Nat} {stack : Data} (value : Word) (lookup : table[code]? = some r)
    (fits : stack.length ≤ limit) (gate : nodeGate r f stack.length = .execute) :
    r.code = code ∧ Permitted r stack value :=
  ⟨(selected lookup).1,admitted (selected lookup).2 value fits gate⟩

end Ghost.VMStack

#print axioms Ghost.VMStack.frozenFirst
#print axioms Ghost.VMStack.underflow
#print axioms Ghost.VMStack.interval
#print axioms Ghost.VMStack.overflow
#print axioms Ghost.VMStack.addressLast
#print axioms Ghost.VMStack.canPeek
#print axioms Ghost.VMStack.passes
#print axioms Ghost.VMStack.depthBound
#print axioms Ghost.VMStack.tableExact
#print axioms Ghost.VMStack.dispatchExactly
#print axioms Ghost.VMStack.tableMinimum
#print axioms Ghost.VMStack.exactMaximum
#print axioms Ghost.VMStack.admitted
#print axioms Ghost.VMStack.instruction
