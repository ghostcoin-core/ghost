import CommitApply

namespace Ghost.PageCommit
open Ghost.SnapshotPages

inductive Issue where
  | clean | wrapped | closed | gap | failure | retryFailure | missing | short
  deriving DecidableEq

inductive Status where
  | success | closed | failure | missing | short
  deriving DecidableEq

structure Seen where
  count : Nat
  actions : List LeafAction
  status : Status
  leaves : List UInt8
  deriving DecidableEq

structure Trial where
  first : Nat
  width : Nat
  pending : List Nat
  issue : Issue
  atSlot : Nat
  observed : Seen

def sample (value : Nat) (salted : Bool) : Note :=
  ⟨value.toUInt8 :: List.replicate 31 0, List.replicate 380 0,
   if salted then some (List.replicate 16 0) else none⟩

def pendingAt (t : Trial) (i : Nat) : Option Note :=
  if i ∈ t.pending then some (sample (i-t.first+101) false) else none

def record (t : Trial) (i : Nat) : LeafWord :=
  let clean := LeafWord.found (stored [0,0,0,0,0,0,0,7] (sample (i-t.first+1) (decide (i%2 ≠ 0))))
  if i = t.atSlot then
    match t.issue with
    | .failure | .retryFailure => .failed 1
    | .missing => .absent
    | .short => .found [1,2,3]
    | _ => clean
  else clean

def sampleSource (t : Trial) : LeafSource :=
  ⟨[],record t,fun i =>
    if i = t.atSlot ∧ (t.issue = .gap ∨ t.issue = .retryFailure) then .exhausted
    else .key 4 [] i (record t i)⟩

def status : LeafError → Status
  | .database 2 => .closed
  | .database _ => .failure
  | .missing _ => .missing
  | .width _ => .short

def runTrial (t : Trial) : Seen :=
  let indices := List.range' t.first t.width
  let head := acquire (sampleSource t) (pendingAt t) (decide (t.issue ≠ .wrapped))
    (if t.issue = .closed then some 2 else none) indices
  let answer := resume (sampleSource t) (pendingAt t) indices head
  match answer.result with
  | .ok notes => ⟨head.notes.length,answer.actions,.success,notes.map (fun n => n.leaf.headD 0)⟩
  | .error e => ⟨head.notes.length,answer.actions,status e,[]⟩

end Ghost.PageCommit
