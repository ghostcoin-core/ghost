import MemSequence
import MemObserved

namespace Ghost.VMMemory

def args (xs : List Nat) : Args := fun i => xs[i]?.getD 0

def agrees (e : Example) : Bool :=
  match findOp e.code with
  | none => false
  | some op =>
    decide (e.gas < modulus ∧ e.before.bytes ≤ cap ∧ e.before.bytes%32 = 0 ∧
      e.before.cache = total (words e.before.bytes) ∧
      charge op (args e.args) e.env e.before e.gas = e.after)

theorem profile : ops.map (fun op => (op.code,op.constant)) = observedOps := by decide

theorem observations : frames.length = 134 ∧ quotes.length = 39 ∧
    (frames.filter (·.after.status == .enter)).length = 92 ∧
    (frames.filter (·.after.status == .overflow)).length = 7 ∧
    (frames.filter (·.after.status == .outOfGas)).length = 35 ∧
    (frames.filter fun e => e.after.status != .enter && e.before.cache != e.after.mem.cache).length = 28 := by
  decide

theorem gasCases :
    quotes.all (fun q => decide (memoryGas q.before q.bytes = q.result)) = true := by decide

theorem compiledCharges : frames.all agrees = true := by decide

theorem fromFrame {e : Example} (member : e ∈ frames) :
    ∃ op ∈ ops, op.code = e.code ∧ Correct op (args e.args) e.env e.before e.gas e.after := by
  have test := List.all_eq_true.mp compiledCharges _ member
  cases h : findOp e.code with
  | none => simp [agrees,h] at test
  | some op =>
    simp only [agrees,h,decide_eq_true_eq] at test
    obtain ⟨gas,small,aligned,cost,same⟩ := test
    obtain ⟨present,code⟩ := selected h
    rw [← same]
    exact ⟨op,present,code,correct present ⟨small,aligned,cost⟩ gas _ _⟩

end Ghost.VMMemory

#print axioms Ghost.VMMemory.profile
#print axioms Ghost.VMMemory.observations
#print axioms Ghost.VMMemory.gasCases
#print axioms Ghost.VMMemory.compiledCharges
#print axioms Ghost.VMMemory.fromFrame
