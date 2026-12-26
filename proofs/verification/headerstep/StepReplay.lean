import StepInheritance

namespace Ghost.HeaderStep

open Ghost.HeaderParse

structure Proposal where
  id : UInt8
  parent : UInt8
  number : Nat
  time : Nat
  amount : UInt8

structure Scenario where
  start : Nat
  total : Nat
  now : Nat
  headers : List Proposal

structure Entry where
  id : Nat
  parent : Nat
  number : Nat
  time : Nat
  total : Nat
  deriving DecidableEq

structure Report where
  added : List Added
  error : Option Fault
  route : List Nat
  best : Nat
  held : List Entry
  deriving DecidableEq

def label (id : UInt8) : Bytes := List.replicate 31 0 ++ [id]

-- The sequence fixtures use a distinct byte label in place of the full
-- original slice. The raw fixtures below carry the entire encoded input.
def proposal (p : Proposal) : Parsed :=
  ⟨[p.id],label p.id,label p.parent,if p.amount = 0 then [] else [p.amount],p.number,p.time⟩

def inputs (now : Nat) : Inputs where
  now := now
  drift := 2
  required := fun _ time => if time = 50 then 10 else 1
  seed := fun height => height / 10
  key := fun _ height => if height = 40 then none else some (height/10)
  verify := fun bytes _ _ => if bytes = [200] then some 1 else none

def initial (height total : Nat) : State := trust 1 [] 0 height 0 total

def insertEntry (a : Entry) : List Entry → List Entry
  | [] => [a]
  | b :: rest => if a.id ≤ b.id then a :: b :: rest else b :: insertEntry a rest

def report (t : Trace) : Report :=
  let entries := t.state.held.map (fun b => Entry.mk b.id b.parent b.number b.time b.total)
  ⟨t.added,t.error,t.state.tip.route,t.state.tip.total,
    entries.foldr insertEntry []⟩

def replay (sample : Scenario × Report) : Bool :=
  let c := inputs sample.1.now
  let s := initial sample.1.start sample.1.total
  let hs := sample.1.headers.map proposal
  decide (report (serial c s hs) = sample.2) && decide (report (batch c 2 s hs) = sample.2)

structure RawSample where
  runs : List (UInt8 × Nat)
  id : UInt8
  isSaved : Bool
  result : Decision Added
  stored : Bool

def rawReplay (sample : RawSample) : Bool :=
  let raw := sample.runs.flatMap (fun run => List.replicate run.2 run.1)
  let c := { inputs 50 with verify := fun _ _ _ => if sample.id = 200 then some 1 else none }
  let check := if sample.isSaved then saved else regular
  let result := addBytes (fun _ => label sample.id) c check (initial 0 2) raw
  match result with
  | .error e => decide (sample.result = .error e) && !sample.stored
  | .ok (s,a) =>
    let found := (lookup s.held sample.id.toNat).map Block.raw
    decide (sample.result = .ok a) && (sample.stored == decide (found = some raw))

theorem fixture_key (now : Nat) (input : List Parsed) : Inherits (inputs now) input := by
  intro prior _ next _ k _ height epoch key
  simp only [inputs,keyFor] at epoch key ⊢
  split at key
  · contradiction
  · split
    · omega
    · rw [epoch,key]

theorem fixture_work (now : Nat) : Positive (inputs now) := by
  intro n t
  simp only [inputs]
  split <;> decide

theorem fixture_routes (sample : Scenario) (bound : sample.total ≤ Clock.maxValue) (workers : Nat) :
    let final := (batch (inputs sample.now) workers (initial sample.start sample.total)
      (sample.headers.map proposal)).state
    Consistent final ∧ final.pin = 1 ∧ final.start = sample.start :=
  batch_consistent (trusted bound) (fixture_work _) (compatible (fixture_key _ _) _ _)

#print axioms fixture_key
#print axioms fixture_work
#print axioms fixture_routes

end Ghost.HeaderStep
