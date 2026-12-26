import EraTypes

namespace Ghost.EraArchive

def samples : List (List Nat × Nat × Nat × Nat × Nat) := [
  ([], 0, 0, 0, 0),
  ([0], 0, 0, 0, 1),
  ([8388607, 0], 0, 0, 8388607, 2),
  ([8388607, 1], 2, 1, 0, 0),
  ([8388607, 2], 1, 1, 2, 1),
  ([8388608], 1, 1, 0, 0),
  ([8388609], 1, 1, 0, 0),
  ([1, 18446744073709551615, 1], 2, 2, 1, 1),
  ([1, 8388608, 1], 2, 2, 1, 1),
  ([8388608, 8388609, 0], 2, 2, 0, 1)]

def actualCount : Nat := 257
def actualFileHead : Nat := 257
def actualWeightMax : Nat := 513
def actualDirect : Nat := 3
def actualReplayed : Nat := 3
def actualFrozen : Nat := 258
def actualStarts : List Nat := [0, 128, 256]
def actualWidths : List Nat := [128, 128, 2]
def actualRestored : Bool := true
def actualReexported : Bool := true
def actualStopHead : Nat := 256
def actualStopSnap : Nat := 128
def actualStopSyncs : Nat := 2

end Ghost.EraArchive
