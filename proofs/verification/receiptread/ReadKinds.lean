import ReadFailure

namespace Ghost.ReceiptRead
open HeaderParse

structure Tags where
  commit : Bytes
  reveal : Bytes
  policy : Bytes

inductive Layout where
  | commit | shortReveal | reveal | policy
  deriving DecidableEq

structure Appended where
  tree : Nat
  position : Nat
  leaf : Bytes
  note : Bytes
  salt : Option Bytes
  deriving DecidableEq

inductive Record where
  | commit (row : Appended) (amount : Bytes)
  | reveal (row : Appended) (marker party out : Bytes)
  deriving DecidableEq

def part (bs : Bytes) (offset width : Nat) := (bs.drop offset).take width

end Ghost.ReceiptRead
