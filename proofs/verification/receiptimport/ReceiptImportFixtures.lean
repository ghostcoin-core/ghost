import ReceiptImportLayout

namespace Ghost.ReceiptImport

-- A test hash is named by its block number. The other header at height two
-- is named 52. Two distinct cumulative gas values label each receipt group.
inductive Field where
  | canonical | receipts | header | body | td | number
  deriving DecidableEq

inductive Observed where
  | row (number : Nat) (group : Group) (td : Nat)
  | sync | mark (hash : Nat) | truncate (n : Nat)
  | drop (field : Field) (id : Nat) | clean
  | present (n : Nat) (known : Bool)
  | body (n : Nat) | group (n : Nat) (rs : Group)
  | write (bytes : Nat) | ack | reset
  deriving DecidableEq

inductive Site where
  | empty | short | nilBlock | nilTx | noTotal
  | none | genesis | append | sync | coldStop | cleanup | truncate | live | tail | sentinel | wrapped
  deriving DecidableEq

structure Scenario where
  limit : Nat
  weights : List Nat
  known : List Nat := []
  missing : Nat := 0
  stop : Nat := 0
  unlink : Nat := 0
  blob : Nat := 0
  rewind : Nat := 0
  snap : Nat := 0
  reject : Nat := 0
  undecided : Nat := 0
  closed : Bool := false
  seeded : Bool := false
  extra : Bool := false
  fault : Site := .none

structure Row where
  scenario : Scenario
  index : Nat
  error : Option Fault
  snap : Nat
  frozen : Nat
  stored : List Group
  trace : List Observed

def fixtureWriteError (x : Scenario) : Option Fault :=
  match x.fault with
  | .live => some (.other 1)
  | .sentinel => some .interrupted
  | .wrapped => some .wrapped
  | _ => none

def fixturePair (x : Scenario) (n : Nat) : Pair :=
  let data : Access := {
    header := n != x.missing, stopped := x.stop == 1 || n == x.stop, known := x.known.contains n,
    bytes := x.weights[n-1]?.getD 1, flushError := fixtureWriteError x }
  let tx : Tx := if x.fault = .nilTx ∧ n = 3 then ⟨0,false,false⟩
    else if n = x.blob then ⟨3, true, true⟩ else ⟨0, false, true⟩
  let block : Block := {
    present := !(x.fault == .nilBlock && n == 3)
    key := ⟨n, n⟩, parent := if n = x.unlink then 999 else n-1,
    difficulty := n+1, transactions := [⟨0, false, true⟩, tx], access := data }
  (block, [n*10+1, n*10+2])

def fixtureChoice (x : Scenario) (tip snap : Nat) : Choice :=
  { lock := !x.closed, headerHeight := if x.rewind = 0 then 4 else x.rewind,
    snap := ⟨snap, snap⟩, failed := x.undecided == tip, selected := x.reject != tip }

def fixtureCalls (x : Scenario) : Calls :=
  let tip := min 4 x.limit
  let fault := fun s => if x.fault = s then some (Fault.other 1) else none
  let ancient : Ancient := {
    genesis := {key := ⟨0,0⟩, parent := 0, difficulty := 10}
    frozen := if x.seeded then 1 else 0
    genesisError := fault .genesis
    firstTD := 12
    hasTotal := x.fault != .noTotal
    appendError := fault .append
    syncError := if x.fault = .coldStop then some .interrupted else fault .sync
    previousSnap := x.snap
    choice := fixtureChoice x tip x.snap
    truncateError := fault .truncate
    hashes := if 2 ≤ x.limit then [⟨2,52⟩] else []
    cleanupError := fault .cleanup }
  let snap := if tip = 0 then x.snap else tip
  let last := if x.fault = .tail then some (.other 1) else fixtureWriteError x
  ⟨x.limit, ancient, ⟨fixtureChoice x 4 snap, last⟩⟩

def fixtureResult (x : Scenario) : Result :=
  let input := fetched ([1,2,3,4].map (fixturePair x))
  let rs := if x.extra then input.2 ++ [[123]] else input.2
  if x.fault = .empty then call (fixtureCalls x) [] []
  else call (fixtureCalls x) input.1 (if x.fault = .short then rs.take 2 else rs)

def deleted : Delete → Observed
  | .canonical n => .drop .canonical n
  | .receipts k => .drop .receipts k.hash
  | .header k => .drop .header k.hash
  | .number h => .drop .number h
  | .body k => .drop .body k.hash
  | .td k => .drop .td k.hash

def recorded : Event → List Observed
  | .freeze rs => rs.map (fun r => .row r.pair.1.key.number r.pair.2 r.td)
  | .sync => [.sync]
  | .truncate n _ => [.truncate n]
  | .mark h => [.mark h]
  | .cleanup ds => ds.map deleted ++ [.clean]
  | .ignore p => [.present p.1.key.number true]
  | .absent k => [.present k.number false]
  | .body k => [.body k.number]
  | .receipts p => [.group p.1.key.number p.2]
  | .write _ bytes => [.write bytes]
  | .ack _ => [.ack]
  | .reset => [.reset]
  | _ => []

-- Specific to the test store. Injected truncation errors happen before
-- delegation. Injected append errors return inside the freezer callback.
def fixtureSize (x : Scenario) (n : Nat) : Event → Nat
  | .freeze (r :: rest) =>
    if x.fault = (if r.pair.1.key.number = 0 then Site.genesis else .append) then n
    else n + rest.length + 1
  | .truncate target none => truncated n target
  | _ => n

def checkReturn (r : Row) : Bool :=
  let result := fixtureResult r.scenario
  result.index == r.index && result.error == r.error

def checkStore (r : Row) : Bool :=
  let x := r.scenario
  let ops := (fixtureResult x).actions
  ((published ops).getLast?.map Key.hash).getD x.snap == r.snap &&
    ops.foldl (fixtureSize x) (if x.seeded then 1 else 0) == r.frozen

def checkReadback (r : Row) : Bool :=
  let x := r.scenario
  let ops := (fixtureResult x).actions
  let frozen := ops.foldl (fixtureSize x) (if x.seeded then 1 else 0)
  let stored := [1,2,3,4].map fun n =>
    if n < frozen then (fixturePair x n).2
    else match (committed ops).find? (fun p => p.1.key.number == n) with
      | some p => p.2
      | none => if n ∈ x.known then [999] else []
  stored == r.stored

def checkTrace (r : Row) : Bool :=
  (fixtureResult r.scenario).actions.flatMap recorded == r.trace

end Ghost.ReceiptImport
