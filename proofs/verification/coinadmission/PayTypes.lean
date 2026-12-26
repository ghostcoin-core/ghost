import ClaimPolicy
import CoinReplay
import EncodingResult

namespace Ghost.CoinAdmission

abbrev Bytes := List UInt8
abbrev Anchor := CoinRecovery.Anchor

-- Public numeric fields use their unsigned values. This is the concrete
-- fixed-width representation supplied to the encoder.
def prepend : Nat → Nat → Bytes → Bytes
  | 0, _, tail => tail
  | k+1, x, tail => prepend k (x/256) (x.toUInt8::tail)

def pack (n x : Nat) := prepend n x []

def value (xs : Bytes) := xs.foldl (fun n b => n*256 + b.toNat) 0

structure Snapshot where
  now : RevealEncoding.Chain
  recordTip : RevealEncoding.Tip
  recordChain : Nat
  coin : CoinRecovery.Coin
  state : CoinRecovery.Status
  path : Option Nat
  domain : Bytes
  opening : Option (Nat × Nat)
  price : Except RevealEncoding.QuoteFault Nat

-- Public payments only. Some amount requests a partial payout, none
-- requests the full value after the quote.
structure Terms where
  chain : Nat
  limit : Nat
  recipient : Nat
  partialAmount : Option Nat
  deriving DecidableEq

def Snapshot.selected (s : Snapshot) : Anchor :=
  match s.state with
  | .settled a => a
  | _ => ⟨0,0⟩

def Snapshot.fee (s : Snapshot) : Nat :=
  match s.price with
  | .ok n => n
  | .error _ => 0

structure Request where
  version : Bytes
  chain : Bytes
  domain : Bytes
  height : Nat
  root : Bytes
  recipient : Bytes
  fee : Nat
  payout : Nat
  change : Nat
  nextNumber : Nat
  deriving DecidableEq

inductive Error where
  | chain (fault : RevealEncoding.Fault)
  | rule | wrongKey | reserved | feeLimit | amount | recipient | numbers | proof
  deriving DecidableEq

inductive Call where
  | opening | price | owned | domain
  deriving DecidableEq

structure Gate where
  call : Option Call
  error : Option Error

structure Result where
  error : Option Error
  calls : List Call
  deriving DecidableEq

def run : List Gate → Result
  | [] => ⟨none,[]⟩
  | g::gs =>
    match g.error with
    | some e => ⟨some e,g.call.toList⟩
    | none =>
      let more := run gs
      ⟨more.error,g.call.toList ++ more.calls⟩

def failIf (test : Prop) [Decidable test] (e : Error) :=
  if test then some e else none

def settled (s : Snapshot) (t : Terms) : Option Error :=
  if s.now.tip ≠ s.recordTip ∨ t.chain ≠ s.recordChain then some (.chain .wrongContext) else
  match s.state with
  | .settled _ => none
  | .spent => some (.chain .spent)
  | .empty => some (.chain .empty)
  | .waiting => some (.chain .waiting)

def priceError (s : Snapshot) : Option Error :=
  match s.price with
  | .ok _ => none
  | .error e => some (.chain (RevealEncoding.Coin.failure e))

-- The output fields that the client reads after a supplied proof result.
structure Reply where
  success : Bool
  remainder : Bytes
  note : Bytes
  tag : Bytes
  nextMarker : Bytes
  deriving DecidableEq

end Ghost.CoinAdmission
