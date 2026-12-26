import PageBuckets

namespace Ghost.SnapshotPages

-- These constructors label the scripted storage outcomes and the
-- observable result of the compiled selection and read loop.
inductive BucketIssue where
  | clean | wrapped | closed | gap | failure | missing | short | wrong
  deriving DecidableEq

inductive BucketStatus where
  | success | closed | failure | missing | short | wrong
  deriving DecidableEq

structure BucketSeen where
  events : List LeafAction
  status : BucketStatus
  entries : List Nat
  more : Bool
  next : Nat
  deriving DecidableEq

structure BucketTrial where
  hits : List Nat
  count : Nat
  start : Nat
  limit : Nat
  high : Nat
  issue : BucketIssue
  slot : Nat
  observed : BucketSeen

def trialRecord (t : BucketTrial) (i : Nat) : LeafWord :=
  let clean := LeafWord.found (List.replicate storedSize 0)
  if i = t.slot then
    match t.issue with
    | .failure => .failed 1
    | .missing => .absent
    | .short => .found [17]
    | .wrong => .found (List.replicate 40 0 ++ 128 :: List.replicate 379 0)
    | _ => clean
  else clean

def trialSource (t : BucketTrial) : LeafSource :=
  ⟨[],trialRecord t,fun i =>
    if t.issue = .gap ∧ i = t.slot then .exhausted
    else .key 4 [] i (trialRecord t i)⟩

def trialError : BucketError → BucketStatus
  | .read (.database 2) => .closed
  | .read (.database _) => .failure
  | .read (.missing _) => .missing
  | .read (.width _) => .short
  | .wrongTag _ => .wrong

def trialResult (t : BucketTrial) : BucketSeen :=
  let plan := bucketPlan t.count t.start t.limit t.hits
  let read := readBucket (trialSource t) ⟨0,t.high⟩ (decide (t.issue ≠ .wrapped))
    (if t.issue = .closed then some 2 else none) plan.positions
  match bucketReply plan read.result with
  | .ok out => ⟨read.actions,.success,out.rows.map Prod.fst,out.more,out.next⟩
  | .error e => ⟨read.actions,trialError e,[],false,0⟩

end Ghost.SnapshotPages
