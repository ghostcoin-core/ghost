import MemGrowth

namespace Ghost.VMMemory

-- Budgets are observed at entry to each memory-using instruction.
-- The intervening code can spend or return gas. Only the byte length
-- and the cached expansion cost flow to the next charge here.
structure Entry where
  op : Op
  args : Args
  ctx : Context
  gas : Nat

def run (e : Entry) (m : Memory) := charge e.op e.args e.ctx m e.gas

def expansion (e : Entry) (m : Memory) :=
  e.gas - (run e m).gas - (run e m).child - surcharge e.op e.args e.ctx

def spent (m : Memory) : List Entry → Nat
  | [] => 0
  | e :: es => expansion e m + spent (run e m).mem es

def peak : List Entry → Nat
  | [] => 0
  | e :: es => max (align (need e.args e.op.shape)) (peak es)

inductive Steps : Memory → List Entry → Memory → Prop
  | empty (m : Memory) : Steps m [] m
  | cons {m last : Memory} {e : Entry} {es : List Entry}
      (included : e.op ∈ ops) (fits : e.gas < modulus)
      (enter : (run e m).status = .enter)
      (tail : Steps (run e m).mem es last) : Steps m (e :: es) last

theorem increment {e : Entry} {m : Memory} (ok : Ready m)
    (included : e.op ∈ ops) (fits : e.gas < modulus) (enter : (run e m).status = .enter) :
    Ready (run e m).mem ∧
    (run e m).mem.bytes = max m.bytes (align (need e.args e.op.shape)) ∧
    m.cache + expansion e m = (run e m).mem.cache := by
  have equal := (correct included ok fits e.args e.ctx).exact enter
  obtain ⟨ready,_,_,cost⟩ := stepReady included ok fits enter
  have billed : expansion e m = delta m (need e.args e.op.shape) := by
    unfold expansion run
    omega
  refine ⟨ready,?_,?_⟩
  · rw [run,equal]
    rfl
  · rw [billed,difference ok,run,equal]
    rfl

theorem telescopes {first last : Memory} {entries : List Entry}
    (path : Steps first entries last) (ok : Ready first) :
    Ready last ∧ last.bytes = max first.bytes (peak entries) ∧
      first.cache + spent first entries = last.cache := by
  induction path with
  | empty => simp [peak,spent,ok]
  | @cons m last e es member fits enter _ ih =>
    obtain ⟨ready,sz,fee⟩ := increment ok member fits enter
    obtain ⟨done,totalBytes,totalFee⟩ := ih ready
    rw [spent,peak,totalBytes,← Nat.add_assoc,fee,sz,Nat.max_assoc]
    exact ⟨done,rfl,totalFee⟩

theorem emptyFrame {last : Memory} {entries : List Entry} (path : Steps {} entries last) :
    last.bytes = peak entries ∧ spent {} entries = total (words (peak entries)) := by
  obtain ⟨done,length,price⟩ := telescopes path newReady
  simp only [Nat.zero_max] at length
  rw [done.2.2,length] at price
  exact ⟨length,by simpa using price⟩

theorem samePeak {last other : Memory} {xs ys : List Entry}
    (first : Steps {} xs last) (second : Steps {} ys other) (same : peak xs = peak ys) :
    last.bytes = other.bytes ∧ spent {} xs = spent {} ys := by
  rw [(emptyFrame first).1,(emptyFrame second).1,(emptyFrame first).2,(emptyFrame second).2,same]
  exact ⟨rfl,rfl⟩

end Ghost.VMMemory

#print axioms Ghost.VMMemory.increment
#print axioms Ghost.VMMemory.telescopes
#print axioms Ghost.VMMemory.emptyFrame
#print axioms Ghost.VMMemory.samePeak
