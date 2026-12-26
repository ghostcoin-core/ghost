import MemForward
import MemDynamic

namespace Ghost.VMMemory

def surcharge (op : Op) (a : Args) (c : Context) :=
  op.constant + upfront c op.tariff + additional a c op.tariff

def required (op : Op) (a : Args) (c : Context) (m : Memory) :=
  surcharge op a c + delta m (need a op.shape)

def permit (op : Op) (a : Args) (c : Context) (m : Memory) (gas : Nat) : Prop :=
  need a op.shape ≤ cap ∧ allowed a op.tariff = true ∧ required op a c m ≤ gas

def sizeError (op : Op) (a : Args) (gas : Nat) : Prop :=
  op.constant ≤ gas ∧ modulus - 32 < need a op.shape

def success (op : Op) (a : Args) (c : Context) (m : Memory) (gas : Nat) : Outcome :=
  let room := gas - required op a c m
  let child := forward (isCall op.tariff) room (a 0)
  ⟨.enter,room-child,post m (need a op.shape),child⟩

structure Correct (op : Op) (a : Args) (c : Context) (m : Memory) (gas : Nat) (out : Outcome) : Prop where
  funded : out.status = .enter ↔ permit op a c m gas
  overflow : out.status = .overflow ↔ sizeError op a gas
  exact : out.status = .enter → out = success op a c m gas
  stop : out.status ≠ .enter → out.mem.bytes = m.bytes

variable {op : Op} {a : Args} {c : Context} {m : Memory} {gas n : Nat}

theorem ceiling : cap ≤ modulus-32 := by decide

theorem once (m : Memory) (n : Nat) : post m (align n) = post m n := by
  have id := (alignedExact (aligned n).2.2).2
  simp [post,target,id]

theorem quoteAligned (ok : Ready m) (small : n ≤ cap) :
    memoryGas m (align n) = some (expected m n) := by
  rw [costExact ok,if_pos ((capExact n).mpr small)]
  simp only [expected,delta,once]

def cachedOnly (m : Memory) (n : Nat) := {m with cache := (post m n).cache}

theorem finish (m : Memory) (n : Nat) :
    resize (cachedOnly m n) (align n) = post m n := by
  by_cases more : m.bytes < align n
  · simp [resize,cachedOnly,post,target,more,Nat.max_eq_right (Nat.le_of_lt more)]
  · simp [resize,cachedOnly,post,target,more,Nat.max_eq_left (Nat.le_of_not_lt more)]

theorem staticFailure (short : gas < op.constant) :
    charge op a c m gas = reject .outOfGas gas m := by simp [charge,useGas,short]

theorem shapeFailure (failed : sizeError op a gas) :
    charge op a c m gas = reject .overflow (gas-op.constant) m := by
  simp [charge,useGas,Nat.not_lt_of_ge failed.1,sized,Nat.not_le_of_gt failed.2]

theorem coldFailure (first : op.constant ≤ gas) (fits : need a op.shape ≤ modulus-32)
    (short : gas-op.constant < upfront c op.tariff) :
    charge op a c m gas = reject .outOfGas (gas-op.constant) m := by
  simp [charge,useGas,Nat.not_lt_of_ge first,sized,fits,short]

theorem ceilingFailure (first : op.constant ≤ gas) (fits : need a op.shape ≤ modulus-32)
    (prepaid : upfront c op.tariff ≤ gas-op.constant) (large : cap < need a op.shape) :
    charge op a c m gas =
      reject .outOfGas (gas-op.constant-upfront c op.tariff) m := by
  have over : cap < align (need a op.shape) := Nat.lt_of_lt_of_le large (aligned _).1
  have miss : memoryGas m (align (need a op.shape)) = none := by
    simp [memoryGas,over,show align (need a op.shape) ≠ 0 by omega]
  simp [charge,useGas,Nat.not_lt_of_ge first,sized,fits,Nat.not_lt_of_ge prepaid,miss]

theorem quoted (included : op ∈ ops) (ok : Ready m) (small : need a op.shape ≤ cap)
    (first : op.constant ≤ gas) (prepaid : upfront c op.tariff ≤ gas-op.constant) :
    let n := need a op.shape
    let cash := gas-op.constant-upfront c op.tariff
    charge op a c m gas =
      if allowed a op.tariff then
        settle (cachedOnly m n) (align n) cash (upfront c op.tariff)
          (delta m n + additional a c op.tariff) (isCall op.tariff) (a 0)
      else reject .outOfGas cash (cachedOnly m n) := by
  have result := dynamicExact (member included).2.1 c small (feeBound ok small)
  simp only [charge,sizedSmall small,useGas,Nat.not_lt_of_ge first,Nat.not_lt_of_ge prepaid,
    ↓reduceIte,quoteAligned ok small,expected,result]
  cases allowed a op.tariff <;> rfl

theorem unfunded {out : Outcome} (fail : out.status = .outOfGas)
    (kept : out.mem.bytes = m.bytes) (invalid : ¬ permit op a c m gas) (fits : ¬ sizeError op a gas) :
    Correct op a c m gas out := by
  constructor <;> simp [fail,kept,invalid,fits]

theorem funded (valid : permit op a c m gas) :
    Correct op a c m gas (success op a c m gas) := by
  have small := Nat.le_trans valid.1 ceiling
  have fits : ¬ sizeError op a gas := fun h => (Nat.not_le_of_gt h.2) small
  constructor <;> simp [success,valid,fits]

end Ghost.VMMemory

#print axioms Ghost.VMMemory.ceiling
#print axioms Ghost.VMMemory.once
#print axioms Ghost.VMMemory.quoteAligned
#print axioms Ghost.VMMemory.finish
#print axioms Ghost.VMMemory.staticFailure
#print axioms Ghost.VMMemory.shapeFailure
#print axioms Ghost.VMMemory.coldFailure
#print axioms Ghost.VMMemory.ceilingFailure
#print axioms Ghost.VMMemory.quoted
#print axioms Ghost.VMMemory.unfunded
#print axioms Ghost.VMMemory.funded
