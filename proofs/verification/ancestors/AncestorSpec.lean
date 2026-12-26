import RoutingKnown

namespace Ghost.Ancestors
open Ghost.Routing

-- Hash and root labels preserve equality. A lookup always pairs a hash
-- with its block number. Zero is the empty hash used by the error paths.
structure Key where
  hash : Nat
  height : UInt64
deriving DecidableEq, Repr

structure Block where
  key : Key
  parentHash : Nat
  root : Nat
  bytes : UInt64
deriving DecidableEq, Repr

-- Observations made at one position of the parent walk. The caller
-- supplies the newest block first. Replay proceeds in the other direction.
structure Link where
  block : Block
  available : Bool := false
  recoverable : Bool := false
  restoreError : Err := none
  stopAfterLookup : Bool := false
  stopBeforeImport : Bool := false
  importError : Err := none
deriving DecidableEq, Repr

inductive Search where
  | headers
  | blocks
deriving DecidableEq, Repr

inductive Action where
  | state (block : Key)
  | restore (block : Key)
  | parent (mode : Search) (key : Key)
  | load (block : Key)
  | submit (batch : List Key) (checkSeals setHead : Bool)
  | canonicalTd (block : Key)
  | parentTd (key : Key)
  | write (block : Key) (td : Nat)
  | fork (block : Key)
deriving DecidableEq, Repr

structure Trace (α : Type) where
  actions : List Action
  out : α
deriving DecidableEq, Repr

def log {α : Type} (acts : List Action) (r : Trace α) : Trace α :=
  ⟨acts ++ r.actions, r.out⟩

-- Error tags reserve separate labels for these three local Go errors.
def interrupted : Fault := .supplied 700 {}
def missing : Fault := .supplied 701 {}
def repeatedRoot : Fault := .supplied 702 {}

inductive Located where
  | found (anchor : Key) (pending : List Link)
  | lost
  | failed (err : Fault)
deriving DecidableEq, Repr

structure Recovery where
  hash : Nat
  err : Err
deriving DecidableEq, Repr

structure Batch where
  blocks : List Block
  heavy : Bool
deriving DecidableEq, Repr

structure Response where
  result : Answer
  stopped : Bool
deriving DecidableEq, Repr

abbrev RunBatch := Nat → List Block → Response

structure Canonical where
  hash : Nat
  root : Nat
  storedTd : Option Nat
deriving DecidableEq, Repr

structure Candidate where
  link : Link
  err : Err
  canonical : Option Canonical := none
  known : Bool := false
  parentTd : Nat := 0
  difficulty : Nat := 0
  writeStopped : Bool := false
deriving DecidableEq, Repr

structure Cursor where
  index : Nat
  td : Option Nat
  last : Key
  previous : Key
deriving DecidableEq, Repr

inductive Path where
  | reuse (stored : Option Nat)
  | reject
  | extend
deriving DecidableEq, Repr

inductive Scan where
  | ready (cursor : Cursor)
  | fail (answer : Answer)
deriving DecidableEq, Repr

structure Fork where
  needed : Bool
  err : Err
deriving DecidableEq, Repr

-- Responses to external calls. The header walk starts at it.previous(),
-- which can differ from the block passed to ReorgNeeded.
structure Sources where
  head : UInt64
  fork : Key → Fork
  headers : Key → List Link
  blocks : Key → List Link
  submit : RunBatch

end Ghost.Ancestors
