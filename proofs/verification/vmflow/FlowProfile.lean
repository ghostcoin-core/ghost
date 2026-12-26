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
  | .invoke k => decide (VMCalls.opcode k = op ∧ h = .next)
  | .release => decide (op = 255 ∧ h = .halt)
  | .invalid => decide (h = .invalid)
  | .outside => decide (h ≠ .invalid)
  | .plain action cost =>
    decide (0 < cost ∧ proceeds h ∧ (h = .jump ↔ action = .jump) ∧
      (h = .jumpi ↔ action = .jumpi) ∧ (action = .pc ↔ op = 88))
  | .load | .store | .inspect _ | .exponent => decide (h = .next)
  | .sized action =>
    decide ((memoryOp action).code = op ∧
      h = (if action = .ret then .halt else if action = .revert then .revert else .next))

theorem inventory : instructions.length = 256 ∧
    (instructions.filter (· == .outside)).length = 2 ∧
    (instructions.filter (· == .invalid)).length = 110 ∧
    (instructions.filter fun op => op != .invalid && op != .outside).length = 144 := by decide +kernel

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
    (memoryOp op).constant = (if op = .extCopy then warmPrice else if op = .digest then 30
      else if terminal op || op.topics.isSome then 0 else 3) := by cases op <;> decide +kernel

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

def Scalar.code : Scalar → Nat
  | .sdiv => 5 | .smod => 7 | .addmod => 8 | .mulmod => 9
  | .signExtend => 11 | .slt => 18 | .sgt => 19 | .sar => 29

def Scalar.arity : Scalar → Nat
  | .addmod | .mulmod => 3
  | _ => 2

def Scalar.gas : Scalar → Nat
  | .sdiv | .smod | .signExtend => 5
  | .addmod | .mulmod => 8
  | _ => 3

def Source.code : Source → Nat
  | .address => 48 | .origin => 50 | .caller => 51 | .gasPrice => 58
  | .returnSize => 61 | .blockHash => 64 | .coinbase => 65 | .timestamp => 66
  | .number => 67 | .difficulty => 68 | .gasLimit => 69 | .chainID => 70
  | .selfBalance => 71 | .baseFee => 72

def Source.arity : Source → Nat
  | .blockHash => 1
  | _ => 0

def Source.gas : Source → Nat
  | .blockHash => 20
  | .selfBalance => 5
  | _ => 2

-- The handler, tariff, declared arity and actual accesses are recovered
-- independently by the VM and stack projections.
def fixedRow (n count cost : Nat) (op : Flat) : Prop :=
  let r := row n
  decode n = .plain op cost ∧ n < 256 ∧ r.code = n ∧ n ≠ 88 ∧ r.handler = .next ∧
    r.declared = ⟨count,1⟩ ∧
    r.accesses = (if count = 0 then [.push] else List.replicate (count-1) .pop ++ [.peek])

theorem scalarRows (op : Scalar) : fixedRow op.code op.arity op.gas (.scalar op) := by
  cases op <;> unfold fixedRow <;> decide +kernel

theorem sourceRows (field : Source) : fixedRow field.code field.arity field.gas (.source field) := by
  cases field <;> unfold fixedRow <;> decide +kernel

-- Keep the unmodeled instructions explicit when the node table evolves.
theorem excluded :
    (List.range 256).filter (fun op => decode op == .outside) =
    [240,245] := by decide +kernel

theorem continuingCost {op : Mem} (run : terminal op = false) (a : VMMemory.Args) (c : VMMemory.Context) :
    0 < VMMemory.surcharge (memoryOp op) a c := by
  cases op <;> simp [terminal,VMMemory.surcharge,memoryOp,VMMemory.upfront,VMMemory.additional,
    VMMemory.logBase] at run ⊢ <;> omega

theorem logRow {op : Mem} {n : Nat} (logging : op.topics = some n) :
    n ≤ 4 ∧ decode (160+n) = .sized op ∧ terminal op = false ∧
      memoryOp op = ⟨160+n,0,.region 0 1,.events 1 n⟩ ∧
      (row (160+n)).declared = ⟨2+n,0⟩ ∧
      (row (160+n)).accesses = List.replicate (2+n) .pop := by
  cases op <;> simp [Mem.topics] at logging <;> subst n <;> decide +kernel

theorem copyRow :
    decode 62 = .sized .returnCopy ∧ memoryOp .returnCopy = ⟨62,3,.region 0 2,.perWord 2 3 false⟩ ∧
    (row 62).declared = ⟨3,0⟩ ∧ (row 62).accesses = [.pop,.pop,.pop] := by decide +kernel

def Query.code : Query → Nat
  | .balance => 49 | .size => 59 | .hash => 63

theorem accountRow (query : Query) :
    decode query.code = .inspect query ∧ (row query.code).handler = .next ∧
    (row query.code).accesses = [.peek] ∧ (row query.code).declared = ⟨1,1⟩ ∧
    (row query.code).code = query.code ∧ query.code ≠ 88 := by
  cases query <;> decide +kernel

theorem externalRow :
    decode 60 = .sized .extCopy ∧ (row 60).accesses = [.pop,.pop,.pop,.pop] ∧
    (row 60).declared = ⟨4,0⟩ ∧
    memoryOp .extCopy = ⟨60,warmPrice,.region 1 3,.perWord 3 3 true⟩ ∧
    warmPrice = 100 ∧ coldPrice = 2600 ∧ VMMemory.coldCost + warmPrice = coldPrice := by
  decide +kernel

theorem exponentRow : decode 10 = .exponent ∧ (row 10).handler = .next ∧
    (row 10).accesses = [.pop,.peek] ∧ (row 10).declared = ⟨2,1⟩ ∧
    (row 10).code = 10 ∧ expBase = 10 ∧ expByte = 50 := by decide +kernel

theorem digestRow : decode 32 = .sized .digest ∧ (row 32).handler = .next ∧
    (row 32).accesses = [.pop,.peek] ∧ (row 32).declared = ⟨2,1⟩ ∧
    (row 32).code = 32 ∧ memoryOp .digest = ⟨32,30,.region 0 1,.perWord 1 6 false⟩ := by
  decide +kernel

theorem releaseRow :
    decode 255 = .release ∧ (row 255).handler = .halt ∧
    (row 255).declared = ⟨1,0⟩ ∧ (row 255).accesses = [.pop] ∧
    releaseBase = 5000 ∧ coldPrice = 2600 ∧ releaseCreate = 25000 := by decide +kernel

theorem invokeRow (k : VMCalls.Kind) :
    decode (VMCalls.opcode k) = .invoke k ∧
    row (VMCalls.opcode k) = VMCalls.stackRow k ∧
    (VMCalls.effect k).code = VMCalls.opcode k ∧
    (row (VMCalls.opcode k)).declared = ⟨VMCalls.arity k,1⟩ := by
  cases k <;> decide +kernel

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
#print axioms Ghost.VMFlow.scalarRows
#print axioms Ghost.VMFlow.sourceRows
#print axioms Ghost.VMFlow.excluded
#print axioms Ghost.VMFlow.continuingCost
#print axioms Ghost.VMFlow.logRow
#print axioms Ghost.VMFlow.copyRow
#print axioms Ghost.VMFlow.accountRow
#print axioms Ghost.VMFlow.externalRow
#print axioms Ghost.VMFlow.exponentRow
#print axioms Ghost.VMFlow.digestRow
#print axioms Ghost.VMFlow.releaseRow
#print axioms Ghost.VMFlow.invokeRow
