import RoundWords

namespace Ghost.RecoveryRoundtrip

open PathRecovery

structure Capture where
  current : List (Option StateCopy.Stored)
  origins : List (Option StateCopy.Stored)
  deriving DecidableEq, Repr

structure Frame where
  id : Nat
  root : Root
  storage : Root
  slim : Blob
  values : List Nat
  deriving DecidableEq, Repr

structure Trial where
  owner : Nat
  labels : List Nat
  x : Batch
  y : Batch
  copied : Capture
  final : Capture
  original : Frame
  committed : Frame
  restored : Frame
  history : Archive

def Trial.initial (t : Trial) := t.labels.zip t.original.values

def Trial.base (t : Trial) : Base :=
  ⟨t.owner,StateFinal.patch StateFinal.zeroes t.initial,t.original.slim,word⟩

def Trial.middle (t : Trial) :=
  deepCopy t.base (phase t.base (start t.base) t.x) t.x.writes
def Trial.last (t : Trial) := pair t.base t.x t.y

def capture (t : Trial) (p : Point) : Capture :=
  let names := StateCopy.Key.account t.owner :: t.labels.map (StateCopy.Key.slot t.owner)
  ⟨names.map (StateCopy.staged id p.fields),names.map (StateCopy.first p.fields)⟩

-- A finite association of exact parent and child images with the opaque
-- roots from the node. A mismatch does not receive a matching root.
def slotsMatch (t : Trial) (f : Frame) (slots : Storage) :=
  decide (t.labels.map slots = f.values.map (fun v => blob (stored t.base v)))

def frameMatch (t : Trial) (f : Frame) (state : Image) :=
  (payload (state t.owner) == f.slim) && slotsMatch t f (contents (state t.owner))

def Trial.ops (t : Trial) : Operations where
  decode data := if data = t.original.slim then some t.original.storage else none
  storage values := if slotsMatch t t.original values then t.original.storage else 0
  world state :=
    if frameMatch t t.original state then t.original.root
    else if frameMatch t t.committed state then t.committed.root else 0

def Trial.store (t : Trial) : Store where
  bg := fun _ => none
  op := t.ops
  order := id
  height := 25
  ids root :=
    if root = t.original.root then some t.original.id
    else if root = t.committed.root then some t.committed.id else none
  parentID := t.original.id
  tail := 0

def Trial.record (t : Trial) := RecoveryRoundtrip.record t.store t.base t.last
def Trial.restore (t : Trial) := recover t.store t.base t.last

structure Readout where
  id : Nat
  root : Root
  slim : Blob
  values : List (Option Nat)
  parentID : Option Nat
  childID : Option Nat
  deriving DecidableEq, Repr

def Trial.readback (t : Trial) : Option Readout :=
  t.restore.map fun out =>
    ⟨out.1.id,out.1.root,payload (out.1.state t.owner),
      t.labels.map (fun k => (readSlot out.1.state t.owner k).map number),
      out.2 t.original.root,out.2 t.committed.root⟩

end Ghost.RecoveryRoundtrip
