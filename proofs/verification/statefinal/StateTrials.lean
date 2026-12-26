import StateHistory

namespace Ghost.StateFinal

structure Frame where
  live : Bool
  cleared : Bool
  waiting : Bool
  slots : List (Slot × Word × Word)
  deriving DecidableEq, Repr

structure Observation where
  step : Step
  during : Option (Frame × Writes)
  after : Frame
  deriving DecidableEq, Repr

structure Trial where
  initial : Frame
  rows : List Observation

def probe (source : Backend) (a : Account) : Frame :=
  ⟨a.live,a.cleared,a.waiting,[1,2,3,4].map
    (fun k => (a.cells k,get source a k,getCommitted source a k))⟩

def restore (f : Frame) : Account :=
  ⟨f.live,f.cleared,f.waiting,fun k =>
    match f.slots[k-1]? with
    | some x => x.1
    | none => {}⟩

def during (source : Backend) (a : Account) : Step → Option (Frame × Writes)
  | .tx tx =>
    let pre := opened a tx
    let (t,entries) := nodeBatch source pre.cleared pre.cells tx.writes
    some (probe source {pre with cells := t},entries)
  | _ => none

def observedStep (source : Backend) (f : Frame) (row : Observation) : Prop :=
  let a := restore f
  row.during = during source a row.step ∧ row.after = probe source (nodeStep source a row.step)

-- Each incoming frame was checked as the previous step's result. All
-- observed accesses are within the four keys captured here.
def replay (source : Backend) (f : Frame) : List Observation → Bool
  | [] => true
  | row :: rest =>
    decide (row.during = during source (restore f) row.step) &&
    decide (row.after = probe source (nodeStep source (restore f) row.step)) &&
    replay source row.after rest

def diskSeed (k : Key) : Word :=
  if k = 1 then 17 else if k = 2 then 510 else if k = 4 then 2^255+29 else 0

def testTrial (source : Backend) (tr : Trial) :=
  decide (tr.initial = probe source (fresh true diskSeed)) && replay source tr.initial tr.rows

theorem replayHead (source : Backend) (f : Frame) (row : Observation) (rest : List Observation)
    (ok : replay source f (row :: rest) = true) :
    observedStep source f row ∧ replay source row.after rest = true := by
  simpa [observedStep,replay] using ok

end Ghost.StateFinal

#print axioms Ghost.StateFinal.replayHead
