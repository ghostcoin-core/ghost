import TailPublish

namespace Ghost.TailRead
open Ghost.SnapshotPages Ghost.HistoryFrame

structure Choice where
  first : Slot
  rest : List Slot
  size : Nat

inductive Issue where
  | clean | wrapped | gap | closed | failure | retryFailure | missing | short | height | retryHeight
  deriving DecidableEq

inductive Status where
  | success | closed | failure | missing | short | height | unexpected
  deriving DecidableEq

structure Value where
  position : Nat
  leaf : UInt8
  tag : Bytes
  deriving DecidableEq

structure Seen where
  actions : List LeafAction
  status : Status
  values : List Value
  deriving DecidableEq

structure Trial where
  first : Nat
  count : Nat
  issue : Issue
  spot : Nat
  observed : Seen

def sample (t : Trial) (i : Nat) : LeafWord :=
  let b := (i-t.first+1).toUInt8
  let n : Note := ⟨b::List.replicate 31 0,[b,7,11,23] ++ List.replicate 376 0,
    if i%2 ≠ 0 then some (List.replicate 16 0) else none⟩
  let clean := LeafWord.found (stored [0,0,0,0,0,0,0,7] n)
  if i = t.spot then
    match t.issue with
    | .height | .retryHeight => .found (stored [0,0,0,0,0,0,0,8] n)
    | .missing => .absent
    | .failure | .retryFailure => .failed 1
    | .short => .found [1,2,3]
    | _ => clean
  else clean

def sampleSource (t : Trial) : LeafSource :=
  ⟨[],sample t,fun i =>
    if i = t.spot ∧ (t.issue = .gap ∨ t.issue = .retryFailure ∨ t.issue = .retryHeight)
    then .exhausted
    else .key 4 [] i (sample t i)⟩

def status : Problem → Status
  | .io 2 => .closed
  | .io 1 => .failure
  | .height _ 8 7 => .height
  | .width 3 => .short
  | .missing _ => .missing
  | _ => .unexpected

def runTrial (t : Trial) : Seen :=
  let slots := series ⟨1,lastTree,t.first⟩ 0 t.count
  let tr := readRun (sampleSource t) 7 (decide (t.issue ≠ .wrapped))
    (if t.issue = .closed then some 2 else none) slots
  match tr.result with
  | .error e => ⟨tr.actions,status e,[]⟩
  | .ok es => ⟨tr.actions,.success,es.map (fun e => ⟨e.position,e.leaf.headD 0,e.tag⟩)⟩

end Ghost.TailRead
