import BatchPacking
import BatchRows

namespace Ghost.RootBatch
open Samples

def ancestors : Nat → Nat → List Nat
  | 0, _ => []
  | _+1, 0 => [0]
  | d+1, i+1 => ancestors d (i/2) ++ [i+1]

def seen (j n : Nat) : Bool :=
  if j < 5 then decide ((n*n+n/2+1)%5 = j)
  else decide ((n+2*n/3+2)%5 = j-5)

def entry (n j : Nat) := Root.first 0 ((ancestors 4 n).map (seen j))
def heights (n : Nat) := pack 8 ((List.range 10).map fun j => digit (entry n j))
def eligible (n : Nat) := pack 2 ((List.range 10).map fun j => if (entry n j).isSome then 1 else 0)

def observations (i : Nat) : List Row :=
  (List.range 15).map fun j => (heights i,heights j,eligible j)

theorem fourLevels (d n : Nat) : (ancestors d n).length ≤ d := by
  induction d generalizing n with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    cases n with
    | zero => simp [ancestors]
    | succ i => simp [ancestors,ih]

theorem entriesFit (n j : Nat) : digit (entry n j) < 8 := by
  apply digitsSmall
  rw [List.length_map]
  exact fourLevels _ _

set_option maxRecDepth 8192

theorem sample0 : observations 0 = from0 := by decide +kernel

theorem sample1 : observations 1 = from1 := by decide +kernel

theorem sample2 : observations 2 = from2 := by decide +kernel

theorem sample3 : observations 3 = from3 := by decide +kernel

theorem sample4 : observations 4 = from4 := by decide +kernel

theorem sample5 : observations 5 = from5 := by decide +kernel

theorem sample6 : observations 6 = from6 := by decide +kernel

theorem sample7 : observations 7 = from7 := by decide +kernel

theorem sample8 : observations 8 = from8 := by decide +kernel

theorem sample9 : observations 9 = from9 := by decide +kernel

theorem sample10 : observations 10 = from10 := by decide +kernel

theorem sample11 : observations 11 = from11 := by decide +kernel

theorem sample12 : observations 12 = from12 := by decide +kernel

theorem sample13 : observations 13 = from13 := by decide +kernel

theorem sample14 : observations 14 = from14 := by decide +kernel

end Ghost.RootBatch

#print axioms Ghost.RootBatch.fourLevels
#print axioms Ghost.RootBatch.entriesFit
#print axioms Ghost.RootBatch.sample0
#print axioms Ghost.RootBatch.sample1
#print axioms Ghost.RootBatch.sample2
#print axioms Ghost.RootBatch.sample3
#print axioms Ghost.RootBatch.sample4
#print axioms Ghost.RootBatch.sample5
#print axioms Ghost.RootBatch.sample6
#print axioms Ghost.RootBatch.sample7
#print axioms Ghost.RootBatch.sample8
#print axioms Ghost.RootBatch.sample9
#print axioms Ghost.RootBatch.sample10
#print axioms Ghost.RootBatch.sample11
#print axioms Ghost.RootBatch.sample12
#print axioms Ghost.RootBatch.sample13
#print axioms Ghost.RootBatch.sample14
