import ChoiceRule

namespace Ghost.Choice

structure Row where
  current : Option Nat
  candidate : Option Nat
  height : Nat
  nextHeight : Nat
  trace : List Nat

-- Codes 0, 1, 2 distinguish failure, keep and replace. The other
-- digits record two ordered preserve calls and one random observation.
def code (r : Answer) : Nat :=
  (match r.pick with | none => 0 | some false => 1 | some true => 2) +
  (if r.checked then 3 else 0) + (if r.sampled then 6 else 0)

def policies : List (Option (Bool × Bool)) :=
  [none, some (false,false), some (false,true), some (true,false), some (true,true)]

def outputs (r : Row) : List Nat :=
  policies.flatMap fun p =>
    [true, false, false].map fun draw =>
      code (nodeChoice ⟨r.current, r.candidate, r.height, r.nextHeight, p, draw⟩)

def agrees (r : Row) := outputs r == r.trace

theorem distinctCode (x y : Answer) : code x = code y ↔ x = y := by
  rcases x with ⟨_|(_|_),_|_,_|_⟩ <;> rcases y with ⟨_|(_|_),_|_,_|_⟩ <;> decide

end Ghost.Choice

#print axioms Ghost.Choice.distinctCode
