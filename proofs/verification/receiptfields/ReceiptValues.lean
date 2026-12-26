import Std

namespace Ghost.ReceiptFields

abbrev Bytes := List UInt8

-- Address, topic, block and transaction identities are opaque labels.
structure Payload where
  emitter : Nat
  topics : List Nat
  data : Bytes
  deriving DecidableEq, Repr

structure Status where
  code : Nat
  root : Bytes := []
  deriving DecidableEq, Repr

-- The storage decoder produces these three fields before checking status.
structure Stored where
  tag : Bytes
  total : Nat
  logs : List Payload
  deriving DecidableEq, Repr

structure Raw where
  status : Status
  total : Nat
  logs : List Payload
  deriving DecidableEq, Repr

-- Typed fields at the RLP boundary. Each individual scalar/list codec
-- and the bloom function are treated as external operations.
inductive Field where
  | tag (b : Bytes)
  | cumulative (n : Nat)
  | bloom (value : Nat)
  | logs (events : List Payload)
  | address (a : Nat)
  | topics (ts : List Nat)
  | data (b : Bytes)
  deriving DecidableEq, Repr

inductive Decode where
  | short
  | unsupported
  | malformed
  | invalidStatus
  | accepted
  deriving DecidableEq, Repr

structure Context where
  hash : Nat
  number : Nat
  base : Option Nat
  deriving DecidableEq, Repr

-- Sender is the account selected from the public key or the binding.
-- Creation is represented by the selected sender and nonce.
structure Tx where
  kind : Nat
  hash : Nat
  toNil : Bool
  sender : Nat
  nonce : Nat
  cap : Nat
  tip : Nat
  deriving DecidableEq, Repr

structure Event where
  body : Payload
  height : Nat
  block : Nat
  hash : Nat
  txIndex : Nat
  index : Nat
  removed : Bool
  deriving DecidableEq, Repr

structure Receipt where
  kind : Nat
  hash : Nat
  effective : Nat
  block : Nat
  height : Nat
  txIndex : Nat
  contract : Option (Nat × Nat)
  gas : Nat
  status : Status
  total : Nat
  logs : List Event
  deriving DecidableEq, Repr

structure Cursor where
  tx : Nat
  log : Nat
  previous : Nat
  deriving DecidableEq, Repr

def initial : Cursor := ⟨0,0,0⟩
def width := 2^64

end Ghost.ReceiptFields
