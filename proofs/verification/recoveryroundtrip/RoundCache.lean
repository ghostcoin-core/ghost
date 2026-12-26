import CommitRules
import RoundRun

namespace Ghost.RecoveryRoundtrip

open StateFinal

variable {b : Base} {p : Point} {xs : Writes}

theorem apartBatch (source : Backend) (cleared : Bool) (t : Table) (xs : Writes)
    (k : Nat) (miss : k ∉ xs.map Prod.fst) : (nodeBatch source cleared t xs).1 k = t k := by
  induction xs generalizing t with
  | nil => rfl
  | cons pair xs ih =>
    rcases pair with ⟨i,v⟩
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    simp only [nodeBatch]
    rw [ih _ miss.2]
    simp [nodeWrite,put,miss.1]

theorem apartPhase (r : Ready b p) (x : Batch) (k : Nat)
    (miss : k ∉ x.writes.map Prod.fst)
    (cold : p.obj.cells k = (start b).obj.cells k) :
    (phase b p x).obj.cells k = (start b).obj.cells k := by
  simp [phase,pending,nodeRoot,nodeTx,opened,openNeeded,Batch.tx,r.live,nodeFinish]
  rw [apartBatch _ _ _ _ _ miss,cold]
  rfl

theorem coldOutside (words : Words b) (run : Run b p xs) (k : Nat)
    (miss : k ∉ xs.map Prod.fst) : p.obj.cells k = (start b).obj.cells k := by
  induction run with
  | first x => exact apartPhase (startReady b) x k miss rfl
  | next prev x ih =>
    rw [List.map_append,List.mem_append,not_or] at miss
    exact apartPhase (reached words prev).ready x k miss.2 (ih miss.1)
  | copy _ ih => exact ih miss

-- Each storage cache may be traversed in a different order.
theorem cacheTransfer (t : Table) (ds os ps : List Nat)
    (d : StateCopy.Covers (fun i => (t i).dirty) ds)
    (o : StateCopy.Covers (fun i => (t i).origin) os)
    (w : StateCopy.Covers (fun i => (t i).pending) ps) :
    copyCaches t ds os ps = t := by
  funext k
  rw [copyCaches,StateCopy.fillComplete _ _ d,StateCopy.fillComplete _ _ o,
    StateCopy.fillComplete _ _ w]

-- The transaction keys cover every cache, even for an unchanged
-- write that only warmed the original-value cache. Extra visits
-- copy none into an already empty destination.
theorem cacheCoverage (words : Words b) (run : Run b p xs) (field : Slot → Option Word)
    (cold : ∀ k, field ((start b).obj.cells k) = none) :
    StateCopy.Covers (fun i => field (p.obj.cells i)) (unique (xs.map Prod.fst)) := by
  intro k v hit
  apply (uniqueKeys _ _).mpr
  apply Classical.byContradiction
  intro miss
  change field (p.obj.cells k) = some v at hit
  rw [coldOutside words run k miss,cold] at hit
  contradiction

def deepCopy (b : Base) (p : Point) (xs : Writes) : Point :=
  let ks := unique (xs.map Prod.fst)
  {duplicate b p with obj := {p.obj with cells := copyCaches p.obj.cells ks ks ks}}

theorem deepExact (words : Words b) (run : Run b p xs) :
    deepCopy b p xs = duplicate b p := by
  have caches := cacheTransfer p.obj.cells _ _ _
    (cacheCoverage words run Slot.dirty (fun _ => rfl))
    (cacheCoverage words run Slot.origin (fun _ => rfl))
    (cacheCoverage words run Slot.pending (fun _ => rfl))
  simp only [deepCopy,caches]
  rfl

theorem deepRun (words : Words b) (run : Run b p xs) :
    Run b (deepCopy b p xs) xs := by
  rw [deepExact words run]
  exact .copy run

end Ghost.RecoveryRoundtrip

#print axioms Ghost.RecoveryRoundtrip.apartBatch
#print axioms Ghost.RecoveryRoundtrip.apartPhase
#print axioms Ghost.RecoveryRoundtrip.coldOutside
#print axioms Ghost.RecoveryRoundtrip.cacheTransfer
#print axioms Ghost.RecoveryRoundtrip.cacheCoverage
#print axioms Ghost.RecoveryRoundtrip.deepExact
#print axioms Ghost.RecoveryRoundtrip.deepRun
