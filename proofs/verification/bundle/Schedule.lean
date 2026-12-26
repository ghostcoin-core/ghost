import Std

/- Generated from the pinned node by project.go. -/
namespace Ghost.Bundle

def firstGas : Nat := 26614792
def bodyBytes : Nat := 586
def wireLimit : Nat := 44 * 32
def fixedBytes : Nat := 2 + 8 + 2 + 1638400
def payloadBytes (n : Nat) : Nat := fixedBytes + bodyBytes * n
def rootSlots : Nat := 8 * 29
def blockLimit : Nat := 30000000
def extraGas : Nat := 16 * bodyBytes + 100000
def reserve (n : Nat) : Nat :=
  if n = 0 then 0 else firstGas + (n - 1) * extraGas
def capacity (room : Nat) : Nat :=
  if room < firstGas then 0 else min (1 + (room - firstGas) / extraGas) wireLimit

def windowStart (h : Nat) : Nat := h / 4 * 4
def price (u : Nat) : Nat := u + u / 8 + u / 20000 + 1
def basePart (u gas : Nat) : Nat := gas * price u
def nominal (base : Nat) : Nat :=
  base / 10 + if base % 10 = 0 then 0 else 1
def charge (u gas : Nat) : Nat := basePart u gas + nominal (basePart u gas)
def burn (u gas beta : Nat) : Nat := gas * max beta (price u)
def tip (u gas beta : Nat) : Nat := charge u gas - burn u gas beta

namespace Ownership

inductive Route where
  | coinCheck | coinApply | dataCheck | dataApply
  | policyCheck | policyApply | bundleCheck | bundleApply | bundleVerify
  deriving DecidableEq

def proofBytes : Nat := 1638400
def transfers : Route → Bool
  | .coinCheck => false
  | .coinApply => true
  | .dataCheck => false
  | .dataApply => true
  | .policyCheck => false
  | .policyApply => true
  | .bundleCheck => false
  | .bundleApply => true
  | .bundleVerify => false

end Ownership

end Ghost.Bundle
