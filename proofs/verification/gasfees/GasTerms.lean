import Std

namespace Ghost.GasFees

structure Offer where
  limit : Nat
  cap : Nat
  tip : Nat
  base : Nat
  value : Nat
  deriving DecidableEq, Repr

-- The VM returns the remaining gas before the refund counter is applied.
structure Usage where
  left : Nat
  counter : Nat
  deriving DecidableEq, Repr

inductive Gate where
  | ok
  | feeWide
  | tipWide
  | tipAbove
  | belowBase
  | overflow
  | funds
  | blockGas
  deriving DecidableEq, Repr

structure Purchase where
  status : Gate
  balance : Nat
  pool : Nat
  initial : Nat := 0
  left : Nat := 0
  deriving DecidableEq, Repr

inductive Halt where
  | success
  | reverted
  | exceptional
  deriving DecidableEq, Repr

end Ghost.GasFees
