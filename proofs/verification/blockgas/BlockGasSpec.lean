import ImportGate

namespace Ghost.BlockGas
open Ghost.TxGate

-- An account transaction reserves its limit and may return unused gas.
-- The observation includes any refund and carries the EVM status. Reverts
-- that return a receipt are distinct from handler errors.
structure Input where
  tx : Processor.Tx
  limit : Nat
  returned : Nat := 0
  reverted : Bool := false
deriving DecidableEq, Repr

structure Cost where
  take : Nat
  give : Nat
  success : Bool
deriving DecidableEq, Repr

structure Meter where
  pool : Nat
  used : Nat
deriving DecidableEq, Repr

structure Receipt where
  kind : Nat
  success : Bool
  gas : Nat
  total : Nat
deriving DecidableEq, Repr

def cap : Nat := 2^64

def Meter.balanced (m : Meter) (n : Nat) : Prop :=
  m.pool + m.used = n ∧ n < cap

def Cost.net (c : Cost) := c.take - c.give

def Input.account (x : Input) :=
  x.tx.kind == nodeGhostAccountTxType || x.tx.kind == nodeGhostBindingTxType

def Input.root (x : Input) := x.tx.kind == nodeGhostPublicRootTxType

def needed (x : Input) : Cost :=
  if x.root then ⟨0, 0, true⟩
  else if x.account then ⟨x.limit, x.returned, !x.reverted⟩
  else ⟨x.limit, 0, true⟩

def Input.ready (x : Input) : Prop :=
  admittedTxType x.tx.kind = true ∧ x.tx.handlerOK = true ∧
  x.limit < cap ∧ (x.account = true → x.returned ≤ x.limit)

def Input.fits (x : Input) (m : Meter) : Prop :=
  x.ready ∧ (needed x).take ≤ m.pool

def Meter.next (m : Meter) (x : Input) : Meter :=
  ⟨m.pool - (needed x).net, m.used + (needed x).net⟩

def line (m : Meter) (x : Input) : Receipt :=
  ⟨x.tx.kind, (needed x).success, (needed x).net, (m.next x).used⟩

def stamped (m : Meter) (x : Input) : Processor.Tx :=
  {x.tx with gasAfter := (m.next x).used}

end Ghost.BlockGas
