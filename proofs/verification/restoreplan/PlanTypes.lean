namespace Ghost.RestorePlan

inductive Database where
  | lookupHints | hintOverflow | notes | coinLeaves | coinPages
  | markerHints | markerLeaves | markerPages | lookupLeaves | lookupPages
  deriving DecidableEq

inductive Kind where
  | probe | note | coinLeaves | coinPage | markerHint | markerLeaves | markerPage
  | lookupLeaves | lookupPage | overflow
  deriving DecidableEq

structure Shape where
  database : Database
  kind : Kind
  slot : Nat
  deriving DecidableEq

structure Request where
  shape : Shape
  randomness : Nat
  record : Nat
  deriving DecidableEq

/-- Fixed-width tags and markers are ordered as big-endian naturals. -/
structure Hint where
  tag : Nat
  position : Nat
  index : Nat
  deriving DecidableEq

structure Mark where
  marker : Nat
  position : Nat
  deriving DecidableEq

abbrev Skips := List (Nat × Nat)

inductive Answer where
  | hints (items : List Hint)
  | markers (items : List Mark)
  | note (size token : Nat)
  | leaves (items : List Nat)
  | record (token : Nat)
  deriving DecidableEq

structure Exchange where
  request : Request
  padding : Bool
  answer : Answer
  deriving DecidableEq

inductive Outcome where
  | nothing
  | found (number position : Nat)
  | beyond
  deriving DecidableEq

abbrev Ask := Nat → Nat → Option Nat

structure Question where
  number : Nat
  position : Option Nat
  deriving DecidableEq

structure Search where
  steps : List Question
  outcome : Outcome
  finished : Bool
  deriving DecidableEq

def Search.add (r : Search) (n : Nat) (answer : Option Nat) : Search :=
  {r with steps := ⟨n,answer⟩ :: r.steps}

structure Session where
  probed : Outcome
  exchanges : List Exchange
  deriving DecidableEq

/-- Note token represents the fields used in recomputing the commitment and marker. -/
structure Contents where
  coin : Bool
  number : Nat
  token : Nat
  deriving DecidableEq

inductive Opening where
  | ok (c : Contents)
  | unauthentic
  | other
  deriving DecidableEq

/-- All functions refer to this session and one supplied key and chain.
    Reply inputs include the slot and actual record. -/
structure Observations where
  tag : Nat → Nat
  lookupBuckets : Nat
  markerBuckets : Nat
  overflowBuckets : Nat
  random : Nat → Nat
  count : Shape → Nat
  draw : Shape → Nat
  fetch : Request → Answer
  openNote : Nat → Nat → Opening
  unpad : Nat → Option Nat
  openShort : Nat → Nat → Option Contents
  marker : Contents → Nat
  commitment : Contents → Nat

inductive Verdict where
  | stop (verified : Option Contents)
  | retry (candidate : Nat × Nat)
  deriving DecidableEq

structure Walk where
  sessions : List Session
  verified : Option Contents
  skipped : Skips
  deriving DecidableEq

end Ghost.RestorePlan
