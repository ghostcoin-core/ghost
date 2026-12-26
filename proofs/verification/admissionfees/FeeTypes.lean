import WalletPrice
import HeaderReaders
import EncodingTypes

namespace Ghost.AdmissionFees
open HeaderParse Quote RevealEncoding

-- The authenticated tail is supplied by the chain verifier. This layer
-- performs the actual height lookups and reads the fee fields.
structure Tail where
  tip : Nat
  count : Nat
  headers : List HeaderParse.Bytes

structure Profile where
  tip : Nat
  fields : Nat → Option Parent

def Profile.height (p : Profile) := p.tip + 1
def Profile.parent (p : Profile) := (p.fields p.tip).getD ⟨0,0,0⟩
def Profile.beta (p : Profile) := nextBase p.parent
def Profile.refs (p : Profile) (i : Nat) :=
  if i = p.height then p.beta else ((p.fields i).map Parent.base).getD 0

def Profile.current (p : Profile) (k : Kind) := Bundle.charge (p.refs (start p.height)) (units k)
def Profile.previous (p : Profile) (k : Kind) := Bundle.charge (p.refs (Quote.previous p.height)) (units k)

-- Only actually consulted fields need to be present. In particular a
-- current match never requires a previous-window header.
def Ready (p : Profile) :=
  p.height < 2^64 ∧ (p.fields p.tip).isSome = true ∧ safeHeader p.parent ∧
  (start p.height = p.height ∨ (p.fields (start p.height)).isSome = true)

def Needed (p : Profile) (k : Kind) (paid : Nat) :=
  paid ≠ p.current k → (p.fields (previous p.height)).isSome = true

def Live (p : Profile) (k : Kind) (paid : Nat) :=
  Ready p ∧ Needed p k paid ∧ native k p.refs p.height paid p.beta = true

inductive Outcome where
  | failed (why : QuoteFault)
  | fee (n : Nat)
  deriving DecidableEq

def Outcome.result : Outcome → Except QuoteFault Nat
  | .failed e => .error e
  | .fee n => .ok n

end Ghost.AdmissionFees
