import Std

namespace Ghost.VMStack

-- Words are observed as natural number labels. Arithmetic results and
-- host responses are inputs, independent of the accesses at issue here.
abbrev Word := Nat
abbrev Data := List Word

structure Effect where
  take : Nat
  give : Nat
  deriving DecidableEq, Repr

inductive Access where
  | pop | peek | push
  | dup (rank : Nat)
  | swap (rank : Nat)
  deriving DecidableEq, Repr

inductive Handler where
  | next | halt | invalid | revert
  | jump | jumpi
  | push (size : Nat)
  | dup (rank : Nat)
  | swap (rank : Nat)
  deriving DecidableEq, Repr

structure Row where
  code : Nat
  declared : Effect
  handler : Handler
  accesses : List Access
  reads : List Nat
  frozen : Bool
  constructor : Bool
  external : Bool
  deriving DecidableEq, Repr

structure Frame where
  frozen : Bool := false
  constructing : Bool := false
  allowed : Bool := true
  deriving DecidableEq, Repr

inductive Gate where
  | forbidden (code : Nat)
  | under (depth required : Nat)
  | over (depth maximum : Nat)
  | execute
  deriving DecidableEq, Repr

inductive Exit where
  | next | halt | invalid | revert
  deriving DecidableEq, Repr

structure Probe where
  code : Nat
  low : Nat
  high : Nat
  frozen : Bool
  constructor : Bool
  external : Bool
  afterLow : Nat
  afterHigh : Nat
  status : Exit
  next : Nat
  deriving DecidableEq, Repr

structure Shuffle where
  code : Nat
  words : Data
  deriving DecidableEq, Repr

structure Immediate where
  code : Nat
  available : Nat
  value : Word
  next : Nat
  deriving DecidableEq, Repr

structure Bitmap where
  code : List UInt8
  bytes : List Nat
  deriving DecidableEq, Repr

structure Jump where
  code : List UInt8
  pc : Nat
  stack : Data
  accepted : Bool
  deriving DecidableEq, Repr

end Ghost.VMStack
