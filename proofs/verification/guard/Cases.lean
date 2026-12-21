import Wallet

namespace Ghost.Guard

/-- Concrete ABI inputs for both successful paths. Native calls here
answer from a deterministic fixture. The VM suite uses actual storage. -/
def exampleCall (cancel active : Bool) (blockNumber blockTime : Nat) : World where
  size := if cancel then 516 else 36
  data := fun i => match i with
    | 0 => callHead (if cancel then 3585260519 else 1741957771)
    | 4 => 11
    | 36 => 0
    | 68 => 96
    | 100 => 380
    | _ => 0
  number := blockNumber
  timestamp := blockTime
  accept := fun m => if m.start = 768 then active else true
  response := fun dest i => match dest, i with
    | 256, 3 => 500
    | 256, 5 => 100
    | 256, 6 => 1000
    | 256, 14 => 12345
    | 800, 0 => 11
    | 832, 0 => 25
    | 832, 1 => 475
    | _, _ => 0

theorem exactBoundary :
    let w := exampleCall false false 8740 260200
    run w = some (paid w) := by
  dsimp only
  apply (paysIff _).mpr
  unfold allowsPay ready
  decide

theorem successfulAction :
    let w := exampleCall true true 101 1030
    run w = some (recommitted w) := by
  dsimp only
  apply (recommitsIff _).mpr
  unfold allowsRecommit
  decide

theorem tooSoon : (run (exampleCall false false 8739 260200)).isSome = false ∧
    (run (exampleCall false false 8740 260199)).isSome = false := by decide

theorem needsAction : (run (exampleCall true false 8740 260200)).isSome = false := by decide

end Ghost.Guard

#print axioms Ghost.Guard.exactBoundary
#print axioms Ghost.Guard.successfulAction
#print axioms Ghost.Guard.tooSoon
#print axioms Ghost.Guard.needsAction
