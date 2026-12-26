import Std

namespace Ghost.Choice

-- Compare the two totals read for the current and candidate headers.
-- A supplied callback returns its answers in that same order. The random
-- input is the observed result of the comparison with one half.
structure Race where
  current : Option Nat
  candidate : Option Nat
  height : Nat
  nextHeight : Nat
  retain : Option (Bool × Bool)
  draw : Bool
deriving DecidableEq, Repr

structure Answer where
  pick : Option Bool
  checked : Bool := false
  sampled : Bool := false
deriving DecidableEq, Repr

def keep (x : Race) := x.retain.getD (false,false)

def prefer (x : Race) : Prop :=
  (keep x).1 = false ∧ ((keep x).2 = true ∨ x.draw = true)

def wins (x : Race) (a b : Nat) : Prop :=
  a < b ∨ (a = b ∧ (x.nextHeight < x.height ∨ (x.nextHeight = x.height ∧ prefer x)))

def onTie (x : Race) := x.current ≠ none ∧ x.candidate = x.current ∧ x.nextHeight = x.height

end Ghost.Choice
