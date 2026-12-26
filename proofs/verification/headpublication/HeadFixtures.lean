import HeadBridge

namespace Ghost.HeadPublication

-- The recorder renames the new and previous hashes 1 and 2 respectively.
-- Zero is the absence sentinel. Transaction hashes use nonce labels.
structure Snapshot where
  db : List Nat
  memory : List Nat
  deriving DecidableEq

structure Row where
  b : Block
  index : Index
  history : History
  keys : List Key
  phases : List Snapshot
  root : Option Head
  historyTip : Option Nat
  locations : List (Option Location)

def live : Nat → Option Bytes := fun _ => some []

def snapshot (s : Store) (m : Memory) (n : Nat) : Snapshot :=
  ⟨[readHeaderHash s, readSnapHash s, readBlockHash s, canonical s live n],
   [(currentHeader m).hash, m.hash, (currentSnap m).hash, (currentBlock m).hash,
    ((currentSafe m).map Head.hash).getD 0, ((currentFinal m).map Head.hash).getD 0]⟩

def previous (old : Head) : Store
  | .header | .snap | .block => fixed 32 old.hash
  | .canonical n => if old.number = n then fixed 32 old.hash else []
  | _ => []

def written (row : Row) : Store :=
  install (previous ⟨row.b.head.number - 1, 2⟩) (pending row.b row.index)

def checkPhases (row : Row) : Bool :=
  let n := row.b.head.number
  let old : Head := ⟨n-1, 2⟩
  let m : Memory := ⟨old, 2, old, old, some old, some old⟩
  let s := written row
  let r := writeHeadBlock row.b {index := row.index, history := row.history}
  decide (r.exit = .returned ∧ row.keys = (entries row.b).map Entry.key ∧
    row.phases = [snapshot (previous old) m n, snapshot s m n, snapshot s (applyActions m r.actions) n])

def checkTxs (row : Row) : Bool :=
  let d : Content := ⟨fun _ => none, fun _ _ => none, fun h n =>
    if h = 1 ∧ n = row.b.head.number then some 1 else none, fun _ => row.b.transactions⟩
  let read := readTransaction (written row) d live (fun _ => none)
  decide (row.locations = row.b.transactions.map read)

-- In these fixtures only, the supplied history failure is a missing
-- receipt at height one. Sync retains the genesis prefix.
def checkIndex (row : Row) : Bool :=
  let tip := match row.history with
    | .disabled => none
    | .synced => some 1
    | .failed => some 2
  decide (row.root = rootHead (written row) ∧ row.historyTip = tip)

end Ghost.HeadPublication
