import Std

namespace Ghost.Storage

inductive Kind where
  | td | body | number | header | receipts | preimage
  deriving DecidableEq

-- Opaque labels stand for the actual hashes and encoded values. Some keys
-- use only the hash, others use a height and a hash.
structure Key where
  kind : Kind
  height : Option Nat
  hash : Nat
  deriving DecidableEq

structure Entry where
  key : Key
  value : Nat
  deriving DecidableEq

structure Block where
  height : Nat
  hash : Nat
  parent : Nat
  difficulty : Nat
  body : Nat
  header : Nat
  receipts : Nat
  preimages : List (Nat × Nat)

def imageEntry (p : Nat × Nat) : Entry := ⟨⟨.preimage, none, p.1⟩, p.2⟩

def tags (batch : List Entry) := batch.map (fun e => e.key.kind)

inductive Mode where
  | path | archive | cached
  deriving DecidableEq

structure Ref where
  root : Nat
  height : Nat
  deriving DecidableEq

structure Cache where
  nodes : Nat
  images : Nat
  dirtyMiB : Nat
  elapsed : Int
  interval : Int
  chosenRoot : Option Nat
  capError : Option Nat
  flushError : Option Nat
  -- Pop order after the new reference was pushed. Ties may appear in
  -- either order. No sorting assumption is required for the loop trace.
  queue : List Ref

structure Input where
  block : Block
  parentTD : Option Nat
  batchFailed : Bool
  deleteEmpty : Bool
  stateError : Option Nat
  root : Nat
  mode : Mode
  archiveError : Option Nat
  cache : Cache

inductive Maintenance where
  | reference (root : Nat)
  | push (item : Ref)
  | measure
  | cap (bytes : Int) (error : Option Nat)
  | lookup (chosen : Nat)
  | flush (root : Nat) (error : Option Nat)
  | reset (height : Nat)
  | pop (item : Ref)
  | restore (item : Ref)
  | release (item : Ref)
  deriving DecidableEq

inductive Ack where
  | batch | state | archive
  deriving DecidableEq

inductive Failure where
  | ancestor | state | archive
  deriving DecidableEq

inductive Exit where
  | success
  | error (stage : Failure) (identity : Nat)
  | critical
  deriving DecidableEq

inductive Action where
  | getTD (parent height : Nat)
  | write (entries : List Entry)
  | ack (stage : Ack)
  | commit (height : Nat) (deleteEmpty : Bool)
  | archive (root : Nat)
  | maintain (actions : List Maintenance)
  deriving DecidableEq

structure Outcome where
  exit : Exit
  actions : List Action
  deriving DecidableEq

def before (front : List Action) (r : Outcome) := { r with actions := front ++ r.actions }

def acknowledgments (r : Outcome) := r.actions.filterMap fun a =>
  match a with
  | .ack stage => some stage
  | _ => none

def batches (r : Outcome) := r.actions.filterMap fun a =>
  match a with
  | .write entries => some entries
  | _ => none

end Ghost.Storage
