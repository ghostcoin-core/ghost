-- Generated from the compiled node by record_test.go.
import BlockStorage

namespace Ghost.Storage

inductive Backend where
  | level | pebble
  deriving DecidableEq

structure DiskRow where
  backend : Backend
  mode : Mode
  published : Bool
  parentTD : Nat
  difficulty : Nat
  total : Nat
  batch : List Kind
  live : Bool
  hashNode : Option Bool
  queued : Nat
  reopened : Bool

structure CacheRow where
  published : Bool
  over : Bool
  pressure : Bool
  queued : Nat
  oldest : Nat
  lastWrite : Nat
  reset : Bool
  flushed : Bool
  deriving DecidableEq

def diskRows : List DiskRow :=
  [⟨.level, .archive, false, 1, 5, 6, [.td, .body, .number, .header, .receipts, .preimage], true, some true, 0, true⟩,
   ⟨.level, .archive, true, 1, 5, 6, [.td, .body, .number, .header, .receipts, .preimage], true, some true, 0, true⟩,
   ⟨.level, .cached, false, 1, 5, 6, [.td, .body, .number, .header, .receipts, .preimage], true, some false, 1, false⟩,
   ⟨.level, .cached, true, 1, 5, 6, [.td, .body, .number, .header, .receipts, .preimage], true, some false, 1, true⟩,
   ⟨.level, .path, false, 1, 5, 6, [.td, .body, .number, .header, .receipts, .preimage], true, none, 0, false⟩,
   ⟨.level, .path, true, 1, 5, 6, [.td, .body, .number, .header, .receipts, .preimage], true, none, 0, true⟩,
   ⟨.pebble, .archive, false, 1, 5, 6, [.td, .body, .number, .header, .receipts, .preimage], true, some true, 0, true⟩,
   ⟨.pebble, .archive, true, 1, 5, 6, [.td, .body, .number, .header, .receipts, .preimage], true, some true, 0, true⟩,
   ⟨.pebble, .cached, false, 1, 5, 6, [.td, .body, .number, .header, .receipts, .preimage], true, some false, 1, false⟩,
   ⟨.pebble, .cached, true, 1, 5, 6, [.td, .body, .number, .header, .receipts, .preimage], true, some false, 1, true⟩,
   ⟨.pebble, .path, false, 1, 5, 6, [.td, .body, .number, .header, .receipts, .preimage], true, none, 0, false⟩,
   ⟨.pebble, .path, true, 1, 5, 6, [.td, .body, .number, .header, .receipts, .preimage], true, none, 0, true⟩]

def failureRows : List (Failure × List Kind × Bool) :=
  [(.ancestor, [], false),
   (.state, [.td, .body, .number, .header, .receipts, .preimage], false),
   (.archive, [.td, .body, .number, .header, .receipts, .preimage], true)]

def cacheRows : List CacheRow :=
  [⟨false, false, false, 128, 2, 0, false, false⟩,
   ⟨false, true, false, 128, 2, 0, false, false⟩,
   ⟨true, false, false, 128, 2, 0, false, false⟩,
   ⟨true, true, false, 128, 2, 1, true, true⟩,
   ⟨false, false, true, 128, 2, 0, false, true⟩]

end Ghost.Storage
