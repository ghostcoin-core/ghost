import CallRules

namespace Ghost.VMCalls

open Ghost.VMMemory (Args)

theorem constants : callDepth = 1024 ∧ stipend = 2300 ∧ keepRevertGas ∧ writeRevert := by decide

theorem priced (k : Kind) :
    VMMemory.findOp (opcode k) = some (effect k) ∧ (effect k).code = opcode k ∧
    (effect k).shape = .pair (outputAt k) (outputAt k+1) (inputAt k) (inputAt k+1) ∧
    (effect k).constant = 100 := by cases k <;> decide

theorem allCalls : (VMMemory.ops.filter (fun op => VMMemory.isCall op.tariff)) =
    [effect .call,effect .callCode,effect .delegate,effect .static] := by decide

theorem member (k : Kind) : effect k ∈ VMMemory.ops :=
  (VMMemory.selected (priced k).1).1

theorem restored (depth : Nat) (prior request : Bool) :
    (depth+1)-1 = depth ∧ enterMode prior request = (prior || request) ∧
      exitMode prior request = prior := by
  cases prior <;> cases request <;> simp [enterMode,exitMode]

variable {k : Kind} {p : Parent} {t : Target} {a : Args} {frame : Parent}

theorem frozenFirst (frozen : p.frozen) (denied : t.permitted = false)
    (checked : k = .call ∨ k = .static) :
    dispatch k p t a = .stop .frozenTarget := by
  rcases checked with rfl|rfl <;> simp [dispatch,guardCall,frozen,denied]

theorem writeStop (ro : p.readOnly) (value : a 2 ≠ 0)
    (pass : (p.frozen && !t.permitted) = false) :
    dispatch .call p t a = .stop .writeProtection := by
  simp [dispatch,guardCall,pass,ro,value]

theorem depthFirst (pass : guardCall k p t a = none) (large : callDepth < p.depth) :
    dispatch k p t a = .refused .depth := by simp [dispatch,pass,large]

theorem policyValue (pass : guardCall .call p t a = none) (fits : p.depth ≤ callDepth)
    (value : a 2 ≠ 0) (policy : t.policy) :
    dispatch .call p t a = .refused .policy := by
  simp [dispatch,pass,Nat.not_lt_of_ge fits,value,policy]

theorem balance (pass : guardCall k p t a = none) (fits : p.depth ≤ callDepth)
    (poor : t.canPay = false) (check : k = .callCode ∨ (k = .call ∧ a 2 ≠ 0 ∧ t.policy = false)) :
    dispatch k p t a = .refused .funds := by
  rcases check with rfl|⟨rfl,value,notPolicy⟩
  · simp [dispatch,pass,Nat.not_lt_of_ge fits,poor]
  · simp [dispatch,pass,Nat.not_lt_of_ge fits,poor,value,notPolicy]

theorem missing (pass : guardCall .call p t a = none) (fits : p.depth ≤ callDepth)
    (absent : t.present = false) (zero : a 2 = 0) :
    dispatch .call p t a = .missing := by
  simp [dispatch,pass,Nat.not_lt_of_ge fits,absent,zero]

theorem exactChild (entered : dispatch k p t a = .entered frame) :
    guardCall k p t a = none ∧ p.depth ≤ callDepth ∧ frame = callee k p t a := by
  unfold dispatch at entered
  split at entered
  · contradiction
  next gate =>
    split at entered
    · contradiction
    next fit =>
      refine ⟨gate,by omega,?_⟩
      repeat' first | contradiction | split at entered
      exact (Path.entered.inj entered).symm

theorem nested (entered : dispatch k p t a = .entered frame) :
    frame.depth = p.depth+1 ∧ frame.depth ≤ 1025 ∧
    frame.readOnly = (p.readOnly || k = .static) ∧
    exitMode p.readOnly (decide (k = .static)) = p.readOnly := by
  obtain ⟨_,fits,rfl⟩ := exactChild entered
  have next : p.depth+1 ≤ 1025 := by unfold callDepth at fits; omega
  have exit := (restored p.depth p.readOnly (decide (k = .static))).2.2
  refine ⟨?_,?_,?_,exit⟩ <;> cases k <;> simp [callee,next]

theorem boundary (atLimit : p.depth = callDepth) (entered : dispatch k p t a = .entered frame)
    (child : Kind) (target : Target) (args : Args)
    (pass : guardCall child frame target args = none) :
    frame.depth = 1025 ∧ dispatch child frame target args = .refused .depth := by
  have next := (nested entered).1
  exact ⟨by rw [next,atLimit]; decide,depthFirst pass (by omega)⟩

theorem hasChildAtLimit (k : Kind) :
    let p := Parent.mk 1024 1 2 3 false false
    dispatch k p {} (fun _ => 0) = .entered (callee k p {} (fun _ => 0)) := by
  cases k <;> decide

theorem context (k : Kind) (p : Parent) (t : Target) (a : Args) :
    let child := callee k p t a
    child.self = (if k = .callCode ∨ k = .delegate then p.self else address a) ∧
    child.caller = (if k = .delegate then p.caller else p.self) ∧
    child.value = (if k = .delegate then p.value else amount k a) ∧
    child.readOnly = enterMode p.readOnly (decide (k = .static)) := by
  cases k <;> cases ro : p.readOnly <;> simp [callee,amount,takesValue,enterMode,ro]

end Ghost.VMCalls

#print axioms Ghost.VMCalls.constants
#print axioms Ghost.VMCalls.priced
#print axioms Ghost.VMCalls.allCalls
#print axioms Ghost.VMCalls.member
#print axioms Ghost.VMCalls.restored
#print axioms Ghost.VMCalls.frozenFirst
#print axioms Ghost.VMCalls.writeStop
#print axioms Ghost.VMCalls.depthFirst
#print axioms Ghost.VMCalls.policyValue
#print axioms Ghost.VMCalls.balance
#print axioms Ghost.VMCalls.missing
#print axioms Ghost.VMCalls.exactChild
#print axioms Ghost.VMCalls.nested
#print axioms Ghost.VMCalls.boundary
#print axioms Ghost.VMCalls.hasChildAtLimit
#print axioms Ghost.VMCalls.context
