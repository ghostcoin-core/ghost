import Std

namespace Ghost.ReceiptImport

structure Key where
  number : Nat
  hash : Nat
  deriving DecidableEq

structure Tx where
  kind : Nat
  sidecar : Bool
  present : Bool := true
  deriving DecidableEq

-- A wrapped interruption is a different error identity from the sentinel.
inductive Fault where
  | short | absentBlock | absentTx (j : Nat) | noTotal
  | discontinuity (i : Nat)
  | sidecar (block : Key) (tx : Nat)
  | missing (block : Key)
  | interrupted | wrapped | side
  | other (id : Nat)
  deriving DecidableEq

-- Observations belong to a single occurrence, even if the same hash
-- occurs twice. The byte count is the observed addition to ValueSize.
structure Access where
  header : Bool := true
  stopped : Bool := false
  known : Bool := false
  bytes : Nat := 1
  flushError : Option Fault := none
  deriving DecidableEq

structure Block where
  key : Key
  parent : Nat
  difficulty : Nat
  transactions : List Tx := []
  access : Access := {}
  present : Bool := true
  deriving DecidableEq

abbrev Group := List Nat
abbrev Pair := Block × Group

structure Choice where
  lock : Bool := true
  headerHeight : Nat
  snap : Key
  failed : Bool := false
  selected : Bool := true
  deriving DecidableEq

structure Ancient where
  genesis : Block
  frozen : Nat := 0
  genesisError : Option Fault := none
  firstTD : Nat
  hasTotal : Bool := true
  appendError : Option Fault := none
  syncError : Option Fault := none
  previousSnap : Nat
  choice : Choice
  truncateError : Option Fault := none
  hashes : List Key := []
  cleanupError : Option Fault := none
  deriving DecidableEq

structure Live where
  choice : Choice
  lastError : Option Fault := none
  deriving DecidableEq

structure Calls where
  limit : Nat
  ancient : Ancient
  live : Live
  deriving DecidableEq

structure Frozen where
  pair : Pair
  td : Nat
  deriving DecidableEq

inductive Column where
  | hash | header | body | receipts | difficulty
  deriving DecidableEq

inductive Delete where
  | canonical (height : Nat)
  | receipts (key : Key)
  | header (key : Key)
  | number (hash : Nat)
  | body (key : Key)
  | td (key : Key)
  deriving DecidableEq

inductive Event where
  | enter | leave
  | lock | unlock
  | compare (height : Nat) (candidate : Key)
  | choose (snap candidate : Key)
  | mark (hash : Nat)
  | cache (candidate : Key)
  | gauge (height : Nat)
  | freeze (rows : List Frozen)
  | sync
  | previous (height : Nat)
  | truncate (toSize : Nat) (error : Option Fault)
  | cleanup (keys : List Delete)
  | ignore (pair : Pair)
  | absent (key : Key)
  | body (key : Key)
  | receipts (pair : Pair)
  | write (pairs : List Pair) (bytes : Nat)
  | ack (pairs : List Pair)
  | reset
  deriving DecidableEq

structure Update where
  published : Bool
  actions : List Event
  deriving DecidableEq

structure Result where
  index : Nat
  error : Option Fault
  actions : List Event
  deriving DecidableEq

def ok (actions : List Event := []) : Result := ⟨0, none, actions⟩

def fail (e : Fault) (i : Nat := 0) : Result := ⟨i, some e, []⟩

def before (actions : List Event) (r : Result) : Result :=
  {r with actions := actions ++ r.actions}

def attempt (op : Event) (error : Option Fault) (r : Result) : Result :=
  match error with
  | none => before [op] r
  | some e => ⟨0, some e, [op]⟩

def published (actions : List Event) := actions.filterMap fun a =>
  match a with
  | .cache k => some k
  | _ => none

def ignored (actions : List Event) := actions.filterMap fun a =>
  match a with
  | .ignore p => some p
  | _ => none

def staged (actions : List Event) := actions.filterMap fun a =>
  match a with
  | .receipts p => some p
  | _ => none

def committed (actions : List Event) := actions.flatMap fun a =>
  match a with
  | .ack ps => ps
  | _ => []

end Ghost.ReceiptImport
