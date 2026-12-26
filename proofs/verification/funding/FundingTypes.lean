namespace Ghost.Funding

abbrev Bytes := List UInt8

structure Terms where
  chain : Nat
  genesis : Bytes
  sender : Bytes
  scheme : Nat
  nonce : Nat
  tip : Nat
  fee : Nat
  limit : Nat
  deriving DecidableEq

structure Intent where
  chain : Nat
  entry : Bytes
  value : Nat
  payload : Bytes
  deriving DecidableEq

structure Tx where
  chain : Nat
  nonce : Nat
  tip : Nat
  fee : Nat
  gas : Nat
  destination : Option Bytes
  value : Nat
  payload : Bytes
  access : List (Bytes × List Bytes)
  deriving DecidableEq

structure Request where
  tx : Tx
  terms : Terms
  debit : Nat
  deriving DecidableEq

structure Signed where
  tx : Tx
  scheme : Nat
  sender : Bytes
  hash : Bytes
  deriving DecidableEq

inductive EnvelopeError where
  | kind | encoding (reason : String) | scheme (id : Nat) | length | chain | signature
  deriving DecidableEq

inductive Fault where
  | network | nonce | fee | scheme | debit | envelope (why : EnvelopeError) | mismatch
  deriving DecidableEq

inductive Result (ε α : Type) where
  | ok (x : α)
  | error (e : ε)
  deriving DecidableEq

abbrev Quote := Result Fault Request
abbrev Decoded := Result EnvelopeError Signed
abbrev Decision := Result Fault Bytes

structure Domain where
  chain : Nat
  genesis : Bytes
  deriving DecidableEq

abbrev Verifier := Bytes → Domain → Decoded

structure Observed where
  called : Option Domain
  result : Decision
  deriving DecidableEq

def max64 : Nat := 2^64 - 1
def max128 : Nat := 2^128 - 1
def zeroGenesis : Bytes := List.replicate 32 0

def Terms.fits (t : Terms) : Prop :=
  t.chain ≤ max64 ∧ t.genesis.length = 32 ∧ t.sender.length = 20 ∧
  t.scheme < 2^16 ∧ t.nonce ≤ max64 ∧ t.tip ≤ max128 ∧ t.fee ≤ max128 ∧ t.limit ≤ max128

def checked (n : Nat) : Option Nat := if n ≤ max128 then some n else none

/-- Width of the selected Rust unsigned value, in bytes, before trimming. -/
def bigEndian (width n : Nat) : Bytes :=
  (List.range width).reverse.map fun i => UInt8.ofNat (n >>> (8*i))

def trimmed (width n : Nat) : Bytes :=
  (bigEndian width n).dropWhile (· == 0)

inductive CoinFault where
  | empty | reserved | intent | backup
  deriving DecidableEq

inductive DataFault where
  | funding (e : Fault) | backup | read | content | copy (why : Nat)
  deriving DecidableEq

abbrev DataResult := Result DataFault Request

/-- Results of external backup operations on the note in the public payload. -/
structure OpenChecks where
  parsed : Bool
  decrypted : Bool
  capsuleEmpty : Bool
  leafMatches : Bool
  payloadMatches : Bool
  deriving DecidableEq

structure DataChecks where
  tagMatches : Bool
  number : Nat
  noteAmount : Nat
  ruleEmpty : Bool
  fingerprintPresent : Bool
  lookupPresent : Bool
  deriving DecidableEq

structure FileNote where
  len : Nat
  fingerprint : Bytes
  deriving DecidableEq

/-- At the two copy call sites none is success and some n is the
    externally supplied error, including the equality callback in open. -/
structure CopyVerdict where
  parseError : Option Nat
  openError : Option Nat
  deriving DecidableEq

end Ghost.Funding
