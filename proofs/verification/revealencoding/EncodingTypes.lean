namespace Ghost.RevealEncoding

abbrev Bytes := List UInt8
-- A Rust u128 is represented by its exact big-endian byte string.
abbrev Amount := { b : Bytes // b.length = 16 }

def feeWord (a : Amount) : Bytes := List.replicate 16 0 ++ a.val

inductive Fault
  | wrongContext | wrongTip | spent | empty | waiting | recordMismatch | proofSize
  | fee | feeHeader | feeRange | feeWindow | feeCover
  deriving DecidableEq, Repr

inductive QuoteFault
  | amount | header | range | window | cover
  deriving DecidableEq, Repr

inductive Class
  | coin | data
  deriving DecidableEq, Repr

inductive Call
  | ancestor (height : Nat)
  | price (kind : Class) (amount : Bytes)
  | track
  deriving DecidableEq, Repr

inductive Purpose
  | reveal | revoke
  deriving DecidableEq, Repr

inductive Status
  | spent | empty | waiting | settled (root : Bytes)
  deriving DecidableEq, Repr

def Status.root : Status → Bytes
  | .settled r => r
  | _ => [] -- Never read by Rust after settled() fails.

structure Tip where
  network : Nat
  hash : Bytes
  deriving DecidableEq, Repr

-- Header lookup and pricing are observations at the same immutable chain.
structure Chain where
  tip : Tip
  height : Nat
  roots : Nat → Option Bytes
  quote : Class → Bytes → Except QuoteFault Amount

structure Common where
  now : Chain
  network : Nat
  recordTip : Tip
  version : Bytes
  chain : Bytes
  recordChain : Bytes
  marker : Bytes
  recordMarker : Bytes
  root : Bytes
  fee : Bytes

structure Coin extends Common where
  status : Status
  commitment : Bytes
  recordCommitment : Bytes
  tree : Nat
  recordTree : Nat
  position : Nat
  recordPosition : Nat
  height : Nat
  approved : Amount
  remainder : Bytes
  recipient : Bytes
  out : Bytes
  note : Bytes
  tag : Bytes

structure Data extends Common where
  spent : Bool
  recordRoot : Bytes
  cf : Bytes
  recordCF : Bytes
  purpose : Purpose
  party : Bytes

def checkedSub (a b : Nat) : Option Nat := if a < b then none else some (a - b)

def missingOr (value : Option α) (bad : α → Bool) : Bool :=
  match value with
  | none => true
  | some a => bad a

def stop (test : Bool) (fault : Fault) : Option Fault := if test then some fault else none

-- First failing guard. Later observations are pure and do not affect the result.
def first : List (Option Fault) → Option Fault
  | [] => none
  | none :: rest => first rest
  | some e :: _ => some e

inductive Write
  | put (bytes : Bytes)
  | resize (size : Nat) (fill : UInt8)

def resize (bytes : Bytes) (size : Nat) (fill : UInt8) : Bytes :=
  bytes.take size ++ List.replicate (size - bytes.length) fill

def emit : Bytes → List Write → Bytes
  | b, [] => b
  | b, .put bs :: rest => emit (b ++ bs) rest
  | b, .resize n fill :: rest => emit (resize b n fill) rest

def finish (checks : List (Option Fault)) (writes : List Write) : Except Fault Bytes :=
  match first checks with
  | some e => .error e
  | none => .ok (emit [] writes)

structure Pending where
  network : Nat
  hash : Bytes
  deriving DecidableEq, Repr

end Ghost.RevealEncoding
