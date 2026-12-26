namespace Ghost.HeaderParse

abbrev Bytes := List UInt8

inductive Rule where
  | fixed (width : Nat)
  | bytes (limit : Nat)
  | int (width : Nat)
  deriving DecidableEq

inductive Error where
  | rlp | trailing | itemCount | fieldSize | nonCanonicalInteger | integerRange
  deriving DecidableEq

inductive Result (α : Type) where
  | ok (value : α)
  | error (why : Error)
  deriving DecidableEq

structure Part where
  list : Bool
  prelude : Bytes
  value : Bytes
  deriving DecidableEq

def Part.wire (p : Part) := p.prelude ++ p.value

structure Span where
  start : Nat
  len : Nat
  deriving DecidableEq

def Span.read (s : Span) (raw : Bytes) := (raw.drop s.start).take s.len

structure Fields where
  digest : Bytes
  parent : Bytes
  difficulty : Bytes
  number : Nat
  timestamp : Nat
  deriving DecidableEq

structure Parsed where
  bytes : Bytes
  fields : Fields
  deriving DecidableEq

abbrev Digest := Bytes → Bytes

def digits (xs : Bytes) (acc : Nat) := xs.foldl (fun a b => a*256 + b.toNat) acc
def integer (xs : Bytes) := digits xs 0

end Ghost.HeaderParse
