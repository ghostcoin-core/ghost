import BodyReceipt

namespace Ghost.CommitBody
open Opening

def sample (seed label n : Nat) : Wire :=
  if ((seed = 3 ∨ seed = 5) ∧ label = 11) ∨ ((seed = 4 ∨ seed = 5) ∧ label = 47)
      ∨ (seed = 6 ∧ (label = 23 ∨ label = 37)) then List.replicate n 0
  else if seed = 1 then List.replicate n 255
  else if seed = 2 then List.replicate (n-1) 0 ++ [1]
  else if seed = 7 then (List.range n).map (fun i => (label + i) % 256)
  else List.replicate n label

def publicParts (seed : Nat) : Parts :=
  ⟨sample seed 11 32,sample seed 23 16,sample seed 37 380,sample seed 47 16⟩

def testWire (seed change : Nat) :=
  let w := rustPayload (publicParts seed)
  match change with
  | 0 => w
  | 1 => [0,2] ++ w.drop 2
  | 2 => 1 :: w.drop 1
  | 3 => []
  | 4 => w.take 1
  | 5 => w.take 206
  | 6 => w.take 414
  | 7 => w.take 430
  | 8 => w.take 445
  | _ => w ++ [0]

-- The fixture compares exact gas against the measured cost. The gate
-- depends on the order of these two numbers. The actual cost is supplied.
def observation (k : Kind) (seed change : Nat) (a : Option Int) :
    Outcome × Outcome × Outcome × Nat :=
  let w := testWire seed change
  let to := some (destination k)
  let state := goState to w a (some 1) 1
  let length := if state = .ok then
      (goReceipt k ⟨0,0⟩ (fun _ => 0) (goFields w) (a.getD 0).toNat).length
    else 0
  (goParse k w a, goPool to w a, state, length)

end Ghost.CommitBody
