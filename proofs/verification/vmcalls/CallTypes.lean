import MemProof

namespace Ghost.VMCalls

open Ghost.VMMemory (Args Memory Outcome)

inductive Kind where
  | call | callCode | delegate | static
  deriving DecidableEq, Repr

structure Parent where
  depth : Nat
  self : Nat
  caller : Nat
  value : Nat
  readOnly : Bool
  frozen : Bool
  deriving DecidableEq, Repr

-- Observations at an ordinary, non-native, non-precompile target.
structure Target where
  permitted : Bool := true
  policy : Bool := false
  canPay : Bool := true
  present : Bool := true
  code : Bool := true
  deriving DecidableEq, Repr

inductive Fatal where
  | frozenTarget | writeProtection
  deriving DecidableEq, Repr

inductive Early where
  | depth | policy | funds
  deriving DecidableEq, Repr

inductive Path where
  | stop (why : Fatal)
  | refused (why : Early)
  | missing
  | noCode
  | entered (frame : Parent)
  deriving DecidableEq, Repr

inductive Exit where
  | success | revert | exception
  deriving DecidableEq, Repr

structure Child where
  result : Exit
  left : Nat
  data : List UInt8
  deriving DecidableEq, Repr

structure Returned where
  result : Option Exit
  credit : Nat
  data : List UInt8
  deriving DecidableEq, Repr

structure Resume where
  gas : Nat
  flag : Nat
  memory : List UInt8
  returnData : List UInt8
  deriving DecidableEq, Repr

structure Site where
  kind : Kind
  args : Args
  env : VMMemory.Context
  mem : Memory
  gas : Nat

end Ghost.VMCalls
