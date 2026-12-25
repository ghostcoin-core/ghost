import StorageRows

namespace Ghost.Storage

def baseline : Cache :=
  ⟨0, 0, 2, 0, 1, none, none, none, []⟩

def exampleInput (mode : Mode) (ptd difficulty : Nat) : Input :=
  ⟨⟨1, 10, 9, difficulty, 40, 50, 60, [(70, 80)]⟩, some ptd, false, true,
    none, 90, mode, none, baseline⟩

def maintenanceCalls (r : Outcome) : List Maintenance :=
  r.actions.flatMap fun a => match a with
    | .maintain calls => calls
    | _ => []

def projectedDisk (d : DiskRow) :=
  let x := exampleInput d.mode d.parentTD d.difficulty
  let out := writeBlockWithState x
  let batch := (batches out).headD []
  let pushes := (maintenanceCalls out).countP fun e => match e with
    | .push _ => true
    | _ => false
  (tags batch, (batch.head?.map Entry.value).getD 0, decide (.state ∈ acknowledgments out), pushes)

theorem diskCoverage :
    diskRows.map (fun d => (d.backend, d.mode, d.published)) =
      [Backend.level, .pebble].flatMap (fun b =>
        [Mode.archive, .cached, .path].flatMap (fun m => [(b, m, false), (b, m, true)])) := by
  decide +kernel

theorem batchDifferential :
    diskRows.map projectedDisk = diskRows.map (fun d => (d.batch, d.total, d.live, d.queued)) := by
  decide +kernel

-- These are finite readbacks on the selected backends and clean-stop
-- fixtures. They do not extend the model to arbitrary I/O or crash recovery.
theorem initialHashNodes :
    diskRows.map DiskRow.hashNode = diskRows.map (fun d =>
      if d.mode = .path then none else some (decide (d.mode = .archive))) := by
  decide +kernel

theorem cleanReopen :
    diskRows.map DiskRow.reopened =
      diskRows.map (fun d => decide (d.mode = .archive ∨ d.published = true)) := by
  decide +kernel

def errorInputs : List Input :=
  [{exampleInput .archive 1 5 with parentTD := none},
   {exampleInput .path 1 5 with stateError := some 1},
   {exampleInput .archive 1 5 with archiveError := some 2}]

def projectedError (x : Input) : Option (Failure × List Kind × Bool) :=
  let out := writeBlockWithState x
  match out.exit with
  | .error stage _ => some (stage, tags ((batches out).headD []), decide (.state ∈ acknowledgments out))
  | _ => none

theorem failureDifferential : errorInputs.map projectedError = failureRows.map some := by
  decide +kernel

def projectedCache (published over pressure : Bool) : CacheRow :=
  let q := (List.range 129).map fun i => Ref.mk (i + 1) (i + 1)
  let c := { baseline with
    nodes := if pressure then 2*1024*1024+1 else 0
    elapsed := if over then 2 else 1
    chosenRoot := if published then some 1 else none
    queue := q }
  let base := exampleInput .cached 1 5
  let x := {base with block := {base.block with height := 129}, root := 129, cache := c}
  let trace := maintenanceCalls (writeBlockWithState x)
  let rest := q.drop (released trace).length
  let resets := trace.filterMap fun a => match a with
    | .reset n => some n
    | _ => none
  -- Only in the pressure fixture, capping the cache writes the oldest node.
  let flushed := decide (.flush 1 none ∈ trace ∨ .cap (2*1024*1024 - 102400) none ∈ trace)
  ⟨published, over, pressure, rest.length, (rest.head?.map Ref.height).getD 0,
    resets.headD 0, !resets.isEmpty, flushed⟩

theorem cacheDifferential :
    cacheRows = [projectedCache false false false, projectedCache false true false,
                 projectedCache true false false, projectedCache true true false,
                 projectedCache false false true] := by
  decide +kernel

#print axioms diskCoverage
#print axioms batchDifferential
#print axioms initialHashNodes
#print axioms cleanReopen
#print axioms failureDifferential
#print axioms cacheDifferential

end Ghost.Storage
