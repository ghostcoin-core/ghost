import LoopSource

namespace Ghost.StreamPaths
open Ghost.Opening Ghost.Opening.Frontier

-- Synthetic byte labels for direct evaluation of the full 32-level
-- add/freeze loop. The first byte of nodeEmpty is 19. For an empty tag
-- the first input byte at a join is its level. Separate native cases
-- use a fresh label for each distinct ordered pair of children.
def label (n : Nat) : Digest := fun _ => Fin.ofNat 256 n
def fixed (bytes : List Nat) := label (bytes.headD 0 + 1)

def fixture (inputs : List (Nat × Bool)) : Coins :=
  inputs.foldl (fun before item =>
    add fixed [] depth before (label item.1) (if item.2 then some before.count else none)) (startState _)

def snapshot (inputs : List (Nat × Bool)) : Nat × List (Nat × List Nat) :=
  let out := freeze fixed [] depth (fixture inputs)
  ((out.root 0).val,out.rows.map fun r => (r.item,(List.range depth).map fun j => (r.path j 0).val))

def scan (n p : Nat) := (List.range steps).map (resumeOffsets n p (fun _ => 0))

def lastSiblings : List Nat :=
  let edge : Front := ⟨fun j => label (70+j),label 0⟩
  let state : Coins := ⟨capacity-1,edge,fun _ => 0,[],none⟩
  let out := freeze fixed [] depth (add fixed [] depth state (label 201) (some (capacity-1)))
  (List.range depth).map fun j => ((out.rows[0]?.map fun r => (r.path j 0).val).getD 0)

end Ghost.StreamPaths
