import MemTable
import MemRanges
import VMGate

namespace Ghost.VMMemory

def indices : Shape → List Nat
  | .region i j => [i,j]
  | .fixed i _ => [i]
  | .move i j k => [i,j,k]
  | .pair i j k l => [i,j,k,l]

def feeIndices : Tariff → List Nat
  | .plain => []
  | .perWord i _ ext => if ext then [i,0] else [i]
  | .events i _ | .init i _ => [i]
  | .invoke transfers _ => if transfers then [0,1,2] else [0,1]

def reads (op : Op) := indices op.shape ++ feeIndices op.tariff

def permitted (s : Shape) : Tariff → Bool
  | .plain | .invoke _ _ => true
  | .perWord i rate _ | .init i rate => decide (i ∈ sizes s ∧ rate ≤ 8)
  | .events i n => decide (i ∈ sizes s ∧ n ≤ 4)

def validates (op : Op) : Bool :=
  permitted op.shape op.tariff && decide (op.constant ≤ 32000) &&
    match VMStack.table[op.code]? with
    | none => false
    | some row => (reads op).all (fun i => decide (i ∈ row.reads)) &&
      row.reads.all (fun i => decide (i ∈ reads op))

def findOp (n : Nat) := ops.find? fun op => op.code == n

theorem distinct : (ops.map Op.code).Nodup ∧ ops.length = 22 := by decide

theorem entries : ops.all validates = true ∧
    ops.all (fun op => decide (findOp op.code = some op)) = true := by decide

theorem selected {code : Nat} {op : Op} (lookup : findOp code = some op) :
    op ∈ ops ∧ op.code = code :=
  ⟨List.mem_of_find?_eq_some lookup,beq_iff_eq.mp (List.find?_some (p := fun x : Op => x.code == code) lookup)⟩

theorem member {op : Op} (included : op ∈ ops) :
    findOp op.code = some op ∧ permitted op.shape op.tariff = true ∧ op.constant ≤ 32000 := by
  have check := List.all_eq_true.mp entries.1 op included
  have found := List.all_eq_true.mp entries.2 op included
  simp only [validates,Bool.and_eq_true,decide_eq_true_eq] at check
  exact ⟨of_decide_eq_true found,check.1⟩

theorem linked {op : Op} (included : op ∈ ops) :
    ∃ row, VMStack.table[op.code]? = some row ∧ VMStack.Verified row ∧
      ∀ i, i ∈ reads op ↔ i ∈ row.reads := by
  have check := List.all_eq_true.mp entries.1 op included
  cases h : VMStack.table[op.code]? with
  | none => simp [validates,h] at check
  | some row =>
    simp only [validates,h,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at check
    exact ⟨row,rfl,(VMStack.selected h).2,fun i => ⟨check.2.1 i,check.2.2 i⟩⟩

def back (stack : VMStack.Data) (i : Nat) : Nat := stack[stack.length-i-1]?.getD 0

theorem access {code : Nat} {op : Op} {row : VMStack.Row} {frame : VMStack.Frame}
    {stack : VMStack.Data} (lookup : findOp code = some op)
    (hit : VMStack.table[code]? = some row)
    (gate : VMStack.nodeGate row frame stack.length = .execute)
    (i : Nat) (used : i ∈ reads op) :
    i < stack.length ∧ stack[stack.length-i-1]? = some (back stack i) := by
  obtain ⟨included,rfl⟩ := selected lookup
  obtain ⟨r,got,ok,same⟩ := linked included
  rw [hit] at got
  cases Option.some.inj got
  have pos := ok.before i ((same i).mp used)
  have enough := ((VMStack.passes _ _ _).mp gate).2.1
  have inside : stack.length-i-1 < stack.length := by omega
  exact ⟨by omega,by simp [back,inside]⟩

end Ghost.VMMemory

#print axioms Ghost.VMMemory.distinct
#print axioms Ghost.VMMemory.entries
#print axioms Ghost.VMMemory.selected
#print axioms Ghost.VMMemory.member
#print axioms Ghost.VMMemory.linked
#print axioms Ghost.VMMemory.access
