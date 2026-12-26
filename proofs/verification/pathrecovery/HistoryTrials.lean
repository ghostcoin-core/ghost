import HistoryTrim

namespace Ghost.PathRecovery

structure Encoded where
  h : History
  data : Archive

structure Stored where
  address : Address
  slim : Blob
  root : Root
  first : Blob
  second : Blob
  deriving DecidableEq, Repr

structure Frame where
  id : Nat
  root : Root
  accounts : List Stored
  deriving DecidableEq, Repr

structure Trial where
  key1 : Key
  key2 : Key
  empty : Root
  layers : List Frame
  records : List Encoded
  before : List (Option Nat × Bool)
  after : List (Option Nat × Bool)
  recovered : Frame

def formatOK (r : Encoded) := decide (writeHistory r.h = r.data ∧ readHistory r.data = some r.h)

def storedImage (t : Trial) (f : Frame) : Image := fun addr =>
  match f.accounts.find? (fun a => a.address == addr) with
  | none => none
  | some x =>
    if x.slim.isEmpty then none
    else some ⟨x.slim,put (put emptyStorage t.key1 x.first) t.key2 x.second⟩

def matchesFrame (t : Trial) (s : Image) (f : Frame) : Bool :=
  f.accounts.all (fun a =>
    let value := s a.address
    decide (payload value = a.slim ∧ contents value t.key1 = a.first ∧ contents value t.key2 = a.second))

-- The fixture observed three addresses and two storage keys. Use only
-- those exact values to associate a root with a complete finite snapshot.
def observedOps (t : Trial) : Operations where
  decode slim := ((t.layers.flatMap Frame.accounts).find? (fun a => a.slim == slim)).map Stored.root
  storage slots :=
    let x := slots t.key1
    let y := slots t.key2
    if x.isEmpty && y.isEmpty then t.empty else
      (((t.layers.flatMap Frame.accounts).find? (fun a => a.first == x && a.second == y)).map Stored.root).getD 0
  world s := ((t.layers.find? (matchesFrame t s)).map Frame.root).getD 0

def reverseOrder (xs : List Entry) : List Entry := xs.reverse.map (reindex (fun e => e.slots.reverse))

theorem reversePermutes : Permutes reverseOrder := by
  intro entries
  exact ⟨entries.reverse,fun e => e.slots.reverse,List.reverse_perm _,fun e _ => List.reverse_perm _,rfl⟩

def storedIDs (t : Trial) : StateIDs := fun r =>
  ((t.layers.zip t.before).find? (fun y => y.1.root == r)).bind (fun y => y.2.1)

def recoveredOK (t : Trial) (order : Order) : Bool :=
  match t.layers.head?, t.layers.getLast? with
  | some first,some last =>
    let d := Disk.mk last.id last.root (storedImage t last)
    let rows := t.records.map Encoded.data
    match retained (observedOps t) order first.root d (storedIDs t) 0 rows with
    | none => false
    | some (result,ids) =>
      decide (result.id = first.id ∧ result.root = first.root ∧ t.recovered = first) &&
      matchesFrame t result.state t.recovered &&
      decide (t.layers.map (fun f => ids f.root) = t.after.map Prod.fst)
  | _,_ => false

def oneFrame (t : Trial) (prev post : Frame) (record : Encoded) : Bool :=
  let d := Disk.mk post.id post.root (storedImage t post)
  match nodeRevert (observedOps t) d record.h.header record.h.entries with
  | .error _ => false
  | .ok result =>
    decide (result.id = prev.id ∧ result.root = prev.root) && matchesFrame t result.state prev

def everyFrame (t : Trial) : List Frame → List Encoded → Bool
  | [_],[] => true
  | p :: q :: later,r :: rs => oneFrame t p q r && everyFrame t (q :: later) rs
  | _,_ => false

def beforeAfter (t : Trial) (head : Nat) (known : List (Option Nat × Bool)) : Bool :=
  decide (known.length = t.layers.length) &&
  (t.layers.zip known).all (fun z =>
    let row := z.1
    let id := z.2.1
    let selected := (t.records.take (head - 1)).drop (row.id - 1)
    recoverable row.root id head (selected.map Encoded.data) == z.2.2)

end Ghost.PathRecovery

#print axioms Ghost.PathRecovery.reversePermutes
