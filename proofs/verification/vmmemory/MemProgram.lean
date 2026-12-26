import MemChecks
import VMRun

namespace Ghost.VMMemory

-- The small complete program uses only PUSH0, PUSH1, PUSH2,
-- MSTORE8, MCOPY and RETURN. The interpreter handles all charging.
def move (xs : List UInt8) (dst src count : Nat) :=
  if count = 0 then xs else
    xs.take dst ++ (xs.drop src).take count ++ xs.drop (dst+count)

def write (op : Nat) (a : Args) (xs : List UInt8) : Option (List UInt8) :=
  if op = storeOp then some (xs.set (low (a 0)) (UInt8.ofNat (low (a 1))))
  else if op = copyOp then some (move xs (low (a 0)) (low (a 1)) (low (a 2)))
  else none

structure Script where
  vm : VMStack.State := {}
  gas : Nat
  mem : Memory := {}
  data : List UInt8 := []

def script (code : List UInt8) : Nat → Script → Option (Nat × List UInt8)
  | 0,_ => none
  | fuel+1,s => do
    let op := VMStack.getOp code s.vm.pc
    let row ← VMStack.table[op]?
    if VMStack.nodeGate row {} s.vm.stack.length ≠ .execute then none else
      match pushGas op with
      | some cost =>
        let left ← useGas s.gas cost
        let vm ← VMStack.resume code {} s.vm 0
        script code fuel {s with vm, gas := left}
      | none =>
        let fee ← findOp op
        let a := back s.vm.stack
        let out := charge fee a {} s.mem s.gas
        if out.status ≠ .enter then none else
          let data := resizeData s.data out.mem.bytes
          if op = returnOp then some (out.gas,(data.drop (low (a 0))).take (low (a 1)))
          else
            let vm ← VMStack.resume code {} s.vm 0
            let next ← write op a data
            script code fuel ⟨vm,out.gas,out.mem,next⟩

def result (gas : Nat) := script program program.length {gas}

theorem sequenceCost : sequenceGas = 106 ∧ returned.length = 736 ∧
    returned[0]? = some 122 ∧ returned[1]? = some 122 ∧ returned[704]? = some 83 := by decide

theorem fullBudget : result 1000 = some (1000-sequenceGas,returned) := by decide

theorem exactBudget : result sequenceGas = some (0,returned) := by decide

theorem oneShort : result (sequenceGas-1) = none := by decide

-- The four memory charges in the exact-budget run. The intervening
-- PUSH sequences use 5, 6, 8 and 5 gas respectively.
def fixture (code : Nat) (xs : List Nat) (gas : Nat) : Entry :=
  let op := (findOp code).getD ⟨0,0,.fixed 0 0,.plain⟩
  ⟨op,args xs,{},gas⟩

def trace : List Entry := [fixture storeOp [0,122] 101,fixture storeOp [704,83] 89,
    fixture copyOp [1,0,2] 11,fixture returnOp [0,736] 0]

theorem traceSteps : Steps {} trace ⟨736,70⟩ := by
  unfold trace
  refine .cons (by decide) (by decide) (by decide) ?_
  refine .cons (by decide) (by decide) (by decide) ?_
  refine .cons (by decide) (by decide) (by decide) ?_
  refine .cons (by decide) (by decide) (by decide) ?_
  exact .empty _

theorem splitCost : peak trace = 736 ∧ spent {} trace = 70 ∧
    (trace.map (fun e => surcharge e.op e.args e.ctx)).sum = 12 ∧
    sequenceGas = (5+6+8+5) + 12 + spent {} trace := by
  have peakBytes := (emptyFrame traceSteps).1.symm
  have fee := (emptyFrame traceSteps).2
  change peak trace = 736 at peakBytes
  rw [peakBytes] at fee
  refine ⟨peakBytes,fee.trans (by decide),by decide,?_⟩
  rw [fee]
  decide

end Ghost.VMMemory

#print axioms Ghost.VMMemory.sequenceCost
#print axioms Ghost.VMMemory.fullBudget
#print axioms Ghost.VMMemory.exactBudget
#print axioms Ghost.VMMemory.oneShort
#print axioms Ghost.VMMemory.traceSteps
#print axioms Ghost.VMMemory.splitCost
