import HistoryRecordCopy

namespace Ghost.HistoryRecords

structure Label where
  receipt : Nat
  index : Nat
  kind : Kind
  noteBytes : Nat
  salted : Bool
  deriving DecidableEq

inductive Status where
  | ok (out : List Label)
  | failed (whereAt : Fault)
  deriving DecidableEq

structure Observed where
  status : Status
  counts : List Nat
  deriving DecidableEq

structure Trial where
  input : Input
  actual : Observed

def exactSize : Growth := ⟨fun _ needed => needed,fun _ _ => Nat.le_refl _⟩

def summarize : Reply → Status
  | .failure p => .failed p
  | .records rows => .ok (rows.map fun x =>
      ⟨x.source.receipt,x.source.index,x.part.kind,x.part.width,x.part.salted⟩)

-- Probe each possible starting log. Include zero for a missing or
-- empty receipt to exercise the return before slicing the row.
def countStarts : Receipts → List Nat
  | [] => []
  | row::rest =>
    ((List.range (max 1 row.length)).map fun first => readRows 0 0 first (row::rest)) ++
    countStarts rest

def runTrial (t : Trial) : Observed :=
  ⟨summarize (runAPI exactSize t.input),countStarts (asReceipts t.input)⟩

end Ghost.HistoryRecords
