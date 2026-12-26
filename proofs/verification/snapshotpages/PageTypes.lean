import Std

namespace Ghost.SnapshotPages

abbrev Bytes := List UInt8

inductive Method | pageSet | single
  deriving DecidableEq, Repr

structure Request where
  method : Method
  first : Nat
  size : Nat
  deriving DecidableEq, Repr

def Request.indices (r : Request) := List.range' r.first r.size

structure Note where
  leaf : Bytes
  payload : Bytes
  salt : Option Bytes
  deriving DecidableEq, Repr

structure Reply where
  page : Nat
  kind : Nat
  tree : Nat
  filled : Nat
  entries : Nat
  deriving DecidableEq, Repr

-- A sibling reader is indexed by height within its part of the tree
-- and by the node index at that height. Its hash bytes are opaque.
abbrev Siblings := Nat → Nat → Bytes

inductive HintError | history | root | count
  deriving DecidableEq, Repr

structure Tree where
  kind : Nat
  index : Nat
  root : Nat
  observed : Option Nat
  pages : List (List Note)
  deriving DecidableEq, Repr

structure HintInput where
  kind : Nat
  index : Nat
  tags : List Bytes
  deriving DecidableEq, Repr

end Ghost.SnapshotPages
