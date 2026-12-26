import MarkerCost

namespace Ghost.MarkerSearch
open Ghost.Quota

inductive Mode where
  | warm | cold | different | terminal | penultimate
  deriving DecidableEq

structure Observed where
  prior : Nat
  seen : List Nat
  answer : Option Nat
  points : List Nat
  reads : List Nat
  deriving DecidableEq

structure Trial where
  depth : Nat
  occupied : Nat
  extra : List Nat
  amount : Nat
  mode : Mode
  fault : Option Nat
  actual : Observed

def trialIndex : Mode → Nat
  | .terminal => maxHeight
  | .penultimate => maxHeight-1
  | _ => 0

def initialList (t : Trial) : Reader :=
  fun i => if i < t.occupied ∨ i ∈ t.extra then .stored maxHeight else .missing

def runTrial (t : Trial) : Observed :=
  let fuel := t.depth+1
  let cap := 2^t.depth
  let idx := trialIndex t.mode
  let old := search (initialList t) maxHeight fuel 0 cap
  let first := old.count.getD cap
  let slot := Address.mk idx first
  let rows := placements cap slot t.amount
  let staged := remember slot rows
  let h := match t.mode with
    | .cold => cold
    | .different => {staged with index := idx+1}
    | _ => staged
  let stored := applied (fun _ => initialList t) maxHeight rows idx
  let current := fun i => if t.fault = some i then Record.failed else stored i
  let out := markerCount idx h current fuel cap
  ⟨first,old.positions,out.logical.count,out.logical.positions,out.physical⟩

end Ghost.MarkerSearch
