-- Projected from the selected node's in-memory ordered search.
import SearchNext

namespace Ghost.Writes.Search

def observedLimit : Nat := 5

def observed : Read
  | .indexRoot => 5
  | .leaf 0 0 => 0 <<< 248
  | .leaf 1 0 => 32 <<< 248
  | .branch 1 0 => 2
  | .branch 1 1 => 0
  | .branch 1 2 => 7
  | .leaf 2 0 => 80 <<< 248
  | .branch 2 0 => 1
  | .branch 2 1 => 3
  | .branch 2 2 => 9
  | .leaf 3 0 => 40 <<< 248
  | .branch 3 0 => 4
  | .branch 3 1 => 2
  | .branch 3 2 => 6
  | .leaf 4 0 => 81 <<< 248
  | .branch 4 0 => 7
  | .branch 4 1 => 4
  | .branch 4 2 => 8
  | _ => 0

def observedCases : List (Nat × Nat × Option Prepared) := [
  (1 <<< 248, 0, some ⟨0,7,.branch 1 1,0⟩),
  (16 <<< 248, 0, some ⟨0,3,.branch 1 1,0⟩),
  (32 <<< 248, 0, none),
  (33 <<< 248, 1, some ⟨1,7,.branch 3 1,2⟩),
  (40 <<< 248, 1, none),
  (48 <<< 248, 3, some ⟨3,3,.branch 1 2,7⟩),
  (64 <<< 248, 3, some ⟨3,3,.branch 2 2,9⟩),
  (80 <<< 248, 3, none),
  (81 <<< 248, 2, none),
  (82 <<< 248, 4, some ⟨4,6,.branch 2 2,9⟩),
  (96 <<< 248, 4, some ⟨4,2,.branch 2 2,9⟩),
  (255 <<< 248, 4, some ⟨4,0,.indexRoot,5⟩)]

end Ghost.Writes.Search
