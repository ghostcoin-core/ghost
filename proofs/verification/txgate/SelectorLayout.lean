-- Generated from the selected VM registration and lookup AST.
import TxGateLayout

namespace Ghost.TxGate

inductive SelectedContract where
  | base (address : Nat)
  | modExp (repriced : Bool)
  | blake
deriving DecidableEq, Repr

def nodeBaseAddresses : List Nat := [1, 2, 3, 4, 6, 7, 8, 10, nodeSignatureVerifyAddress]

def nodeSelectorCalls (answer : Nat → Bool) : List Nat :=
  [198] ++ (if answer 198 then [2565] else []) ++ [152]

def nodeOptionalEntries (answer : Nat → Bool) : List (Nat × SelectedContract) :=
  (if answer 198 then [(5, .modExp (answer 2565))] else []) ++
  (if answer 152 then [(9, .blake)] else [])

def nodeFullRegistration {α : Type} (base : Nat → Option α) (entries : List (Nat × α)) :
    Nat → Option α :=
  entries.foldl (fun table entry q => if q = entry.1 then some entry.2 else table q) base

def nodePointRegistration {α : Type} (base : Nat → Option α) (entries : List (Nat × α))
    (q : Nat) : Option α :=
  entries.foldl (fun hit entry => if entry.1 = q then some entry.2 else hit) (base q)

end Ghost.TxGate
