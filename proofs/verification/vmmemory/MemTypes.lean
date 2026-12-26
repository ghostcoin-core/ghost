import Std

namespace Ghost.VMMemory

-- Back i addresses the ith operand from the top. The stack bridge
-- proves each access is within the admitted instruction's input.
abbrev Args := Nat → Nat

inductive Shape where
  | region (offset length : Nat)
  | fixed (offset count : Nat)
  | move (dest src length : Nat)
  | pair (start₁ count₁ start₂ count₂ : Nat)
  deriving DecidableEq, Repr

inductive Tariff where
  | plain
  | perWord (size rate : Nat) (external : Bool)
  | events (size topics : Nat)
  | init (size rate : Nat)
  | invoke (transfers creates : Bool)
  deriving DecidableEq, Repr

structure Op where
  code : Nat
  constant : Nat
  shape : Shape
  tariff : Tariff
  deriving DecidableEq, Repr

structure Context where
  warm : Bool := true
  empty : Bool := false
  deriving DecidableEq, Repr

structure Memory where
  bytes : Nat := 0
  cache : Nat := 0
  deriving DecidableEq, Repr

structure Quote where
  fee : Nat
  cache : Nat
  deriving DecidableEq, Repr

inductive Status where
  | outOfGas | overflow | enter
  deriving DecidableEq, Repr

-- Record the pre-handler state, including the temporary charge cache
-- and gas forwarded by a CALL. Failed frames do not resume.
structure Outcome where
  status : Status
  gas : Nat
  mem : Memory
  child : Nat := 0
  deriving DecidableEq, Repr

def reject (status : Status) (gas : Nat) (m : Memory) : Outcome :=
  ⟨status,gas,m,0⟩

structure Example where
  code : Nat
  args : List Nat
  env : Context
  gas : Nat
  before : Memory
  after : Outcome
  deriving DecidableEq, Repr

structure CostCase where
  before : Memory
  bytes : Nat
  result : Option Quote
  deriving DecidableEq, Repr

end Ghost.VMMemory
