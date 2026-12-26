import ReceiptImportComplete

namespace Ghost.EraArchive
open Ghost.ReceiptImport

-- The weight is the observed RLP block size plus receipt estimates.
-- The bound on buffered weight is independent of actual heap allocation.
structure Entry where
  pair : Pair
  bytes : Nat
  deriving DecidableEq

abbrev Batch := List Entry

structure Plan where
  emitted : List Batch := []
  pending : Batch := []
  bytes : Nat := 0
  deriving DecidableEq

def weight (xs : Batch) := (xs.map Entry.bytes).sum

def material (s : Plan) := s.emitted.flatten ++ s.pending

def payload (xs : Batch) := xs.map Entry.pair

-- Decoded records and observed comparison results. Hashes and roots are
-- abstract identifiers. This model does not execute archived blocks.
structure Row where
  entry : Entry
  index : Nat
  total : Nat
  body : Bool
  uncles : Bool
  receipts : Bool
  deriving DecidableEq

structure Cursor where
  last : Key
  total : Nat
  deriving DecidableEq

end Ghost.EraArchive
