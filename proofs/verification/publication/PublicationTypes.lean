import Std

namespace Ghost.Publication

inductive Status where
  | non | canonical | side
  deriving DecidableEq

-- The payload is the original error identity from the observed call.
inductive Failure where
  | stopped | write (id : Nat) | choice (id : Nat) | reorg (id : Nat)
  deriving DecidableEq

inductive Message where
  | chain (block hash : Nat) (logs : List Nat)
  | logs (entries : List Nat)
  | head (block : Nat)
  | side (block : Nat)
  | removed (entries : List Nat)
  deriving DecidableEq

inductive Action where
  | tryLock | unlock
  | store (block : Nat)
  | current (head : Nat)
  | select (head hash : Nat)
  | reorg (head block : Nat)
  | mark (status : Status)
  | writeHead (block : Nat)
  | evict (hash : Nat)
  | send (message : Message)
  deriving DecidableEq

structure Outcome where
  status : Status
  error : Option Failure
  actions : List Action
  deriving DecidableEq

structure Segment where
  block : Nat
  logs : List Nat
  deriving DecidableEq

-- Blocks, hashes, errors and log entries are labels. oldChain and prior
-- follow Go's newest-first order. prior excludes the new head at index zero.
structure Input where
  block : Nat
  hash : Nat
  parent : Nat
  current : Nat
  logs : List Nat
  emitHeadEvent : Bool
  writeError : Option Nat
  choiceError : Option Nat
  selected : Bool
  reorgError : Option Nat
  oldChain : List Segment
  prior : List Segment

def prepend (front : List Action) (r : Outcome) := {r with actions := front ++ r.actions}

def attempt (action : Action) (error : Option Failure) (next : Outcome) : Outcome :=
  match error with
  | some e => ⟨.non, some e, [action]⟩
  | none => prepend [action] next

def withUnlock (r : Outcome) :=
  {r with actions := .tryLock :: (r.actions ++ [Action.unlock])}

def messages (as : List Action) : List Message :=
  as.filterMap fun a => match a with
    | .send m => some m
    | _ => none

def writes (as : List Action) : List Nat :=
  as.filterMap fun a => match a with
    | .writeHead b => some b
    | _ => none

def evictions (as : List Action) : List Nat :=
  as.filterMap fun a => match a with
    | .evict h => some h
    | _ => none

inductive Phase where
  | dropped | replayed
  deriving DecidableEq

def batch (p : Phase) (logs : List Nat) : Message :=
  match p with
  | .dropped => .removed logs
  | .replayed => .logs logs

def notifyBlock (p : Phase) (b : Nat) : List Message :=
  match p with
  | .dropped => [.side b]
  | .replayed => []

-- The threshold applies after adding a whole block, including all its logs.
def notify (limit : Nat) (p : Phase) (pending : List Nat) : List Segment → List Message
  | [] => if pending.isEmpty then [] else [batch p pending]
  | b :: bs =>
    let more := pending ++ b.logs
    notifyBlock p b.block ++
      if more.length > limit then batch p more :: notify limit p [] bs
      else notify limit p more bs

end Ghost.Publication
