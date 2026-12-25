namespace Ghost.Routing

-- Observations of errors.Is can overlap, e.g. for a joined Go error.
-- tag retains the identity of an error independently of its matches.
structure Flags where
  known : Bool := false
  pruned : Bool := false
  future : Bool := false
  unknown : Bool := false
deriving DecidableEq, Repr

inductive Fault where
  | supplied (tag : Nat) (flags : Flags)
  | late (stamp limit : UInt64)
deriving DecidableEq, Repr

abbrev Err := Option Fault

def flags : Err → Flags
  | some (.supplied _ tags) => tags
  | _ => {}

-- none means no parent header. A present header with a zero state root
-- is distinct from a missing header and does not trigger a second lookup.
inductive Root where
  | zero
  | present
  | absent
deriving DecidableEq, Repr

structure Snapshots where
  enabled : Bool := false
  current : Bool := false
  previous : Option Root := none
  lookup : Option Root := none
deriving DecidableEq, Repr

-- clock holds the bits of Unix seconds. The limit is computed modulo 2^64.
structure Timing where
  clock : UInt64 := 0
  stamp : UInt64 := 1
  zeroDifficulty : Bool := false
deriving DecidableEq, Repr

-- Observations belong to this call and position. A different view of
-- snapshots is allowed at each of the two loop guards.
structure Row where
  err : Err := none
  scan : Snapshots := {}
  rewrite : Snapshots := {}
  reorg : Bool := false
  forkErr : Err := none
  above : Bool := false
  canonical : Bool := true
  writeErr : Err := none
  time : Timing := {}
deriving DecidableEq, Repr

structure Answer where
  index : Nat
  err : Err
deriving DecidableEq, Repr

structure Context where
  enter : Snapshots := {}
  setHead : Bool := true
  firstParentQueued : Bool := false
  side : Answer := ⟨0, none⟩
  recovery : Err := none
deriving DecidableEq, Repr

inductive Mode where
  | leading
  | following
deriving DecidableEq, Repr

-- Side effects are ordered requests. Counters record additions to the
-- local stats, including the sentinel from it.processed() at batch end.
inductive Event where
  | fork (i : Nat)
  | write (i : Nat)
  | mark (i : Nat)
  | side (i : Nat)
  | recover (i : Nat)
  | attempt (i : Nat)
  | add (i : Nat)
  | remove (i : Nat)
  | report (i : Nat) (err : Err)
  | stats (queued ignored : Nat)
deriving DecidableEq, Repr

inductive Exit where
  | normal (position : Answer)
  | returned (value : Answer)
deriving DecidableEq, Repr

structure Result where
  events : List Event
  exit : Exit
deriving DecidableEq, Repr

def emit (events : List Event) (r : Result) : Result := ⟨events ++ r.events, r.exit⟩
def finish (i : Nat) (e : Err) : Result := ⟨[], .returned ⟨i, e⟩⟩

def current : List Row → Err
  | [] => none
  | b :: _ => b.err

inductive Admission where
  | reject (e : Fault)
  | ignore
  | enqueue
deriving DecidableEq, Repr

end Ghost.Routing
