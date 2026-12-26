import CopyHistory

namespace Ghost.StateCopy

structure Round where
  owner : Nat
  fresh : Nat
  used : Nat
  free : Nat
  copies : Nat

structure Probe where
  steps : List Round
  frames : List (List Nat)
  child : List Nat
  parent : List Nat

-- Fixture labels for the nonces and slot values. The Go overlay decodes
-- the storage representation before assigning the same labels.
def coded (n : Nat) : Stored :=
  if n = 0 then none else some [n.toUInt8]

def valueCode (v : Stored) : Nat := match v with
  | some [label] => label.toNat
  | _ => 0

def tag : Option Stored → Nat
  | none => 0
  | some none => 1
  | some (some v) => 2 + valueCode (some v)

def ownerKeys : List Key := [.account 11, .account 29, .slot 11 4, .slot 11 7]

def initial : Values
  | .account 11 => coded 1
  | .slot 11 4 => coded 127
  | _ => none

def hashed (a : Nat) := 100 + a

def traverse : Orders :=
  ⟨[129,111], ⟨[111], fun _ => [4,7]⟩, [11,29], ⟨[11], fun _ => [7,4]⟩⟩

def view (s : Fields) : List Nat :=
  ownerKeys.map (fun k => tag (staged hashed s k)) ++ ownerKeys.map (fun k => tag (first s k))

def readValues (v : Values) : List Nat := ownerKeys.map fun k => valueCode (v k)

def nextState (s : Fields) (w : Round) :=
  let next := update hashed initial
  let s := next s (.account 11) (coded w.owner)
  let s := next s (.account 29) (coded w.fresh)
  let s := next s (.slot 11 4) (coded w.used)
  next s (.slot 11 7) (coded w.free)

def copyFrames (s : Fields) : Nat → List (List Nat) × Fields
  | 0 => ([], s)
  | n + 1 =>
    let after := copyFields s traverse
    let rest := copyFrames after n
    (view after :: rest.1, rest.2)

def replay (s : Fields) : List Round → List (List Nat) × Fields
  | [] => ([], s)
  | w :: ws =>
    let after := nextState s w
    let copies := copyFrames after w.copies
    let rest := replay copies.2 ws
    (view after :: (copies.1 ++ rest.1), rest.2)

def frames (p : Probe) :=
  view (copyFields {} traverse) :: (replay {} p.steps).1

def reopened (p : Probe) := readValues (current hashed initial (replay {} p.steps).2)

def recovered (p : Probe) := readValues (restored hashed initial (replay {} p.steps).2)

end Ghost.StateCopy
