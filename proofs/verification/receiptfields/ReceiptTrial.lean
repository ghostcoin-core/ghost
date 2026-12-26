import ReceiptLookup
import ReceiptGas
import ReceiptFeed

namespace Ghost.ReceiptFields

structure Trial where
  hash : Nat
  number : Nat
  header : Option (Option Nat)
  txs : List Tx
  body : Bool
  stored : Option (List Stored)
  key : Nat
  indexed : Bool
  canonical : Bool

structure Report where
  raw : Option (List Raw)
  logs : Option (List (List Payload))
  full : Option (List Receipt)
  live : List Event
  removed : List Event
  queried : Option (Nat × Receipt)
  deriving DecidableEq, Repr

def predict (t : Trial) : Report :=
  let h : Context := ⟨t.hash,t.number,nodeBase t.header⟩
  let full := readFull h (if t.body then some t.txs else none) t.stored
  ⟨readRaw t.stored, readLogs t.stored, full, collect h t.txs t.stored false,
    collect h t.txs t.stored true, lookup t.indexed t.canonical t.header.isSome t.key full⟩

structure CodecRow where
  kind : Nat
  short : Decode
  malformed : Decode
  invalidStatus : Decode
  success : Decode
  index : Bool
  deriving DecidableEq, Repr

-- Only the distinction between one byte and more than one byte is used
-- before dispatch. The framing outcome and status tag enter separately.
def checkCode (k : Nat) : CodecRow :=
  ⟨k,nodeTyped 1 k none,nodeTyped 2 k none,nodeTyped 2 k (some [2]),
    nodeTyped 2 k (some [1]),nodeIndices.contains k⟩

end Ghost.ReceiptFields
