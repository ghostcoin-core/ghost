import FrozenComplete

namespace Ghost.FrozenRange

/-- A temporary table captured from disk. The first index entry may
contain file metadata. The dictionary records independent codec outputs. -/
structure Fixture where
  raw : Bool
  items : Nat
  hidden : Nat
  offset : Nat
  entries : List Entry
  files : List Bytes
  dictionary : List (Bytes × Bytes)

inductive Mode where
  | normal
  | closed
  | missing (id : Nat)
  | short (id : Nat)

structure Probe where
  start : Nat
  count : Nat
  budget : Nat
  mode : Mode := .normal

structure Observation where
  physical : Result (List Nat × Bytes)
  output : Result (List Bytes)
  rawCapacity : List Nat
  deriving DecidableEq, Repr

def Fixture.content (f : Fixture) (file : Nat) : Bytes := f.files[file]?.getD []

def Fixture.load (f : Fixture) (q : Probe) (n : Nat) : Result (List Chunk) :=
  let atIndex := q.start - f.offset
  match normalize atIndex ((f.entries.drop atIndex).take (n+1)) with
  | [] => .failed (.index 1)
  | first :: rest =>
    if rest.length = n then .ok (fromIndex f.content first rest) else .failed (.index 1)

def Fixture.convert (f : Fixture) (b : Bytes) : Result Bytes :=
  if f.raw then .ok b else
    match f.dictionary.lookup b with
    | some x => .ok x
    | none => .failed (.decode 1)

def Fixture.declared (f : Fixture) (b : Bytes) : Nat :=
  match f.convert b with
  | .ok v => v.length
  | .failed _ => 0

def Mode.unavailable : Mode → Bool
  | .closed => true
  | _ => false

def Mode.present (mode : Mode) (file : Nat) : Bool :=
  match mode with
  | .missing id => file != id
  | _ => true

def Mode.failure (mode : Mode) (c : Chunk) : Option Nat :=
  match mode with
  | .short id => if id = c.file ∧ 0 < width c then some 1 else none
  | _ => none

def physicalResult (g : Gate) (load : Nat → Result (List Chunk))
    (read : Chunk → Result Bytes) (budget : Nat) : Result (List Nat × Bytes) :=
  match g with
  | .unknownTable => .failed .table
  | .closed => .failed .closed
  | .bounds => .failed .outside
  | .ready n =>
    match load n with
    | .failed e => .failed e
    | .ok xs =>
      let chosen := diskPlan width budget 0 0 xs
      match checked read (spans (xs.length+1) chosen) with
      | .failed e => .failed e
      | .ok chunks => .ok (chosen.map width, chunks.flatten)

def capacities (offset : Nat) : List Bytes → List Nat
  | [] => []
  | b :: bs => viewCapacity offset b.length :: capacities (offset+b.length) bs

theorem caps_exact (offset : Nat) (bs : List Bytes) :
    capacities offset bs = bs.map List.length := by
  induction bs generalizing offset with
  | nil => rfl
  | cons x xs ih => simp [capacities, (full_view [] offset x.length).2, ih]

def observe (f : Fixture) (q : Probe) : Observation :=
  let g := gate true q.mode.unavailable false false f.items q.start f.hidden q.count
  let read := fetch f.content q.mode.present q.mode.failure
  let output := request g (f.load q) read f.declared f.convert q.budget
  let caps := match output with
    | .ok rows => if f.raw then capacities 0 rows else []
    | .failed _ => []
  ⟨physicalResult g (f.load q) read q.budget, output, caps⟩

end Ghost.FrozenRange
