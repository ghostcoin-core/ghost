import Std

namespace Ghost.PathRecovery

abbrev Address := Nat
abbrev Key := Nat
abbrev Blob := List UInt8
abbrev Root := Nat

structure Meta where
  parent : Root
  root : Root
  block : Nat
  incomplete : List Address
  deriving DecidableEq, Repr

structure Slot where
  key : Key
  old : Blob
  deriving DecidableEq, Repr

structure Entry where
  address : Address
  old : Blob
  slots : List Slot
  deriving DecidableEq, Repr

structure History where
  header : Meta
  entries : List Entry
  deriving DecidableEq, Repr

structure AccountIndex where
  address : Address
  size : Nat
  offset : Nat
  first : Nat
  count : Nat
  deriving DecidableEq, Repr

structure SlotIndex where
  key : Key
  size : Nat
  offset : Nat
  deriving DecidableEq, Repr

structure Streams where
  accounts : List AccountIndex := []
  storage : List SlotIndex := []
  accountData : Blob := []
  slotData : Blob := []
  deriving DecidableEq, Repr

-- These are the five separate freezer tables in WriteStateHistory order.
structure Archive where
  header : Blob
  accountIndex : Blob
  slotIndex : Blob
  accountData : Blob
  slotData : Blob
  deriving DecidableEq, Repr

structure Cursor where
  account : Nat := 0
  number : Nat := 0
  storage : Nat := 0
  deriving DecidableEq, Repr

-- Append the least significant byte after its higher bytes.
def be : Nat → Nat → Blob
  | 0,_ => []
  | n+1,x => be n (x / 256) ++ [UInt8.ofNat x]

def number (bs : Blob) := bs.foldl (fun n b => n * 256 + b.toNat) 0

def chunks {α : Type} (width : Nat) (parse : Blob → α) : Nat → Blob → List α
  | 0,_ => []
  | n+1,bs => parse (bs.take width) :: chunks width parse n (bs.drop width)

def bound (width value : Nat) := value < 256 ^ width

def Meta.fits (m : Meta) :=
  bound 32 m.parent ∧ bound 32 m.root ∧ bound 8 m.block ∧ ∀ a ∈ m.incomplete, bound 20 a

def AccountIndex.fits (a : AccountIndex) :=
  bound 20 a.address ∧ bound 1 a.size ∧ bound 4 a.offset ∧ bound 4 a.first ∧ bound 4 a.count

def SlotIndex.fits (s : SlotIndex) :=
  bound 32 s.key ∧ bound 1 s.size ∧ bound 4 s.offset

def Streams.fits (s : Streams) :=
  (∀ a ∈ s.accounts, a.fits) ∧ (∀ x ∈ s.storage, x.fits)

def orderedKeys (low : Key) : List Slot → Prop
  | [] => True
  | x :: xs => low < x.key ∧ orderedKeys x.key xs

def ordered (low : Option Address) : List Entry → Prop
  | [] => True
  | x :: xs =>
    (∀ a ∈ low, a < x.address) ∧ orderedKeys 0 x.slots ∧ ordered (some x.address) xs

end Ghost.PathRecovery
