-- Generated from the compiled sorted reader and point reader.
import SortedOutput

namespace Ghost.SortedWitness

structure Observed where
  set : Nat
  stride : Nat
  size : Nat
  chosen : Bool
  records : List (Nat × Nat)

def rows : List Observed := [
  ⟨1, 1, 1332, true, [(0, 0)]⟩,
  ⟨1, 1, 1332, true, [(0, 7), (1, 7), (4, 4), (2, 7), (3, 7)]⟩,
  ⟨1, 2, 1332, false, [(0, 14), (2, 14), (8, 8), (4, 14), (6, 14)]⟩,
  ⟨1, 274877906944, 1332, false, [(0, 824633720832), (274877906944, 824633720832), (549755813888, 549755813888)]⟩,
  ⟨2, 1, 1332, true, [(0, 0)]⟩,
  ⟨2, 1, 1332, true, [(0, 7), (1, 7), (4, 4), (2, 7), (3, 7)]⟩,
  ⟨2, 2, 1332, false, [(0, 14), (2, 14), (8, 8), (4, 14), (6, 14)]⟩,
  ⟨2, 274877906944, 1332, false, [(0, 824633720832), (274877906944, 824633720832), (549755813888, 549755813888)]⟩,
  ⟨3, 1, 1359, true, [(0, 0)]⟩,
  ⟨3, 1, 1359, true, [(0, 7), (3, 7), (2, 7), (4, 4), (1, 7)]⟩,
  ⟨4, 1, 1354, true, [(0, 0)]⟩,
  ⟨4, 1, 1354, true, [(0, 7), (3, 7), (2, 7), (4, 4), (1, 7)]⟩]

end Ghost.SortedWitness
