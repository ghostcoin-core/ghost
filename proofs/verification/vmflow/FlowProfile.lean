import FlowRules

namespace Ghost.VMFlow

def linear : VMStack.Handler → Bool
  | .push _ | .dup _ | .swap _ | .next => true
  | _ => false

def proceeds (h : VMStack.Handler) : Bool :=
  linear h || h = .jump || h = .jumpi

def compliant (op : Nat) : Bool :=
  let h := (row op).handler
  match decode op with
  | .stop => decide (op = 0 ∧ h = .halt)
  | .invalid => decide (h = .invalid)
  | .outside => decide (h ≠ .invalid)
  | .plain action cost =>
    decide (0 < cost ∧ proceeds h ∧ (h = .jump ↔ action = .jump) ∧
      (h = .jumpi ↔ action = .jumpi) ∧ (action = .pc ↔ op = 88))
  | .load | .store => decide (h = .next)
  | .sized action =>
    decide ((memoryOp action).code = op ∧
      h = (if action = .ret then .halt else if action = .revert then .revert else .next))

theorem inventory : instructions.length = 256 ∧
    (instructions.filter (· == .outside)).length = 41 ∧
    (instructions.filter (· == .invalid)).length = 110 ∧
    (instructions.filter fun op => op != .invalid && op != .outside).length = 105 := by decide +kernel

theorem linked : (List.range 256).all compliant = true := by decide +kernel

theorem handler {n : Nat} (valid : n < 256) :
    compliant n ∧ VMStack.table[n]? = some (row n) := by
  obtain ⟨r,someRow,_⟩ := VMStack.everyByte n valid
  exact ⟨List.all_eq_true.mp linked n (List.mem_range.mpr valid),by simp [row,someRow]⟩

theorem plainCost {n cost : Nat} {action : Flat} (valid : n < 256)
    (kind : decode n = .plain action cost) :
    0 < cost ∧ proceeds (row n).handler ∧ ((row n).handler = .jump ↔ action = .jump) ∧
    ((row n).handler = .jumpi ↔ action = .jumpi) ∧ (action = .pc ↔ n = 88) := by
  have checked := (handler valid).1
  simpa only [compliant,kind,decide_eq_true_eq] using checked

theorem dynamicCost (op : Mem) :
    memoryOp op ∈ VMMemory.ops ∧
    VMMemory.findOp (memoryOp op).code = some (memoryOp op) ∧
    (memoryOp op).constant = (if terminal op then 0 else 3) := by cases op <;> decide

theorem storageRows :
    decode 84 = .load ∧ decode 85 = .store ∧
    (row 84).accesses = [.peek] ∧ (row 85).accesses = [.pop,.pop] ∧
    (row 84).declared = ⟨1,1⟩ ∧ (row 85).declared = ⟨2,0⟩ := by decide

theorem jumps :
    decode 86 = .plain .jump 8 ∧ (row 86).handler = .jump ∧ (row 86).accesses = [.pop] ∧
    decode 87 = .plain .jumpi 10 ∧ (row 87).handler = .jumpi ∧ (row 87).accesses = [.pop,.pop] ∧
    decode 91 = .plain .stack 1 ∧ decode 88 = .plain .pc 2 := by decide

theorem stopTag : decode 0 = .stop ∧ (row 0).declared = ⟨0,0⟩ := by decide

-- Non-instruction bytes may contain arbitrary data, including excluded
-- opcodes. This finite check considers only the decoded code segments.
def supported (p : Program) : Bool :=
  (List.range p.code.length).all fun i =>
    !(VMStack.isInstruction p.code i) || decode (VMStack.getOp p.code i) != .outside

def Covered (p : Program) :=
  ∀ i, i < p.code.length → VMStack.Boundary p.code 0 i →
    decode (VMStack.getOp p.code i) ≠ .outside

theorem supportExact (p : Program) : supported p ↔ Covered p := by
  simp only [supported,List.all_eq_true,List.mem_range,Covered]
  constructor
  · intro yes i inside start
    have yesHere := yes i inside
    simpa [(VMStack.boundaryExact inside).mpr start] using yesHere
  · intro yes i inside
    by_cases pos : VMStack.isInstruction p.code i = true
    · simp [yes i inside ((VMStack.boundaryExact inside).mp pos)]
    · simp [pos]

end Ghost.VMFlow

#print axioms Ghost.VMFlow.inventory
#print axioms Ghost.VMFlow.linked
#print axioms Ghost.VMFlow.handler
#print axioms Ghost.VMFlow.plainCost
#print axioms Ghost.VMFlow.dynamicCost
#print axioms Ghost.VMFlow.storageRows
#print axioms Ghost.VMFlow.jumps
#print axioms Ghost.VMFlow.stopTag
#print axioms Ghost.VMFlow.supportExact
