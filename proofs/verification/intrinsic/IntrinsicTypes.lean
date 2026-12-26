import Std

namespace Ghost.Intrinsic

inductive Destination where
  | call
  | create
  | coin
  | data
  deriving DecidableEq, Repr

def Destination.commit (d : Destination) : Bool := d == .coin || d == .data

-- Gas sees the length of each tuple's key list, including repetitions.
-- Neither the actual address nor a key's contents affect this charge.
structure Access where
  address : Nat
  keys : List Nat
  deriving DecidableEq, Repr

structure Counts where
  bytes : Nat
  nz : Nat
  tuples : Nat
  keys : Nat
  deriving DecidableEq, Repr

inductive Kind where
  | account
  | binding
  deriving DecidableEq, Repr

def modulus : Nat := 2^64
def top : Nat := modulus - 1

end Ghost.Intrinsic
