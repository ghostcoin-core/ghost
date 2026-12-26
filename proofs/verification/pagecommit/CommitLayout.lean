-- Generated from the typed history.go page branch and readPagePrefix.
import PageLease

namespace Ghost.PageCommit
open Ghost.SnapshotPages

abbrev Pending := Nat → Option Note

def pageSize : Nat := 4096
def modulus : Nat := 4294967296
def threshold : Nat := 8

def validTree (kind : Nat) := decide (kind = 0 ∨ kind = 1)

def closes (valid : Bool) (last : Nat) := valid && decide ((last+1) % pageSize = 0)

def pageStart (last : Nat) := ((last+1) % modulus + modulus - pageSize) % modulus

def pageNumber (last : Nat) := last / pageSize

def slotAt (first offset : Nat) := (first + offset) % modulus

def scanCount (p : Pending) : List Nat → Nat
  | [] => 0
  | i::is => if (p i).isSome then 0 else scanCount p is + 1

def startScan (n : Nat) (disk : Bool) := if n < threshold then false else disk

def retry (i : Nat) := i

def probe (s : LeafSource) (i : Nat) : Option (Except LeafError Note) :=
  if nextWord s i = .absent then none else some (decodeLeaf i (nextWord s i))

def atSlot (s : LeafSource) (p : Pending) (i : Nat) : Except LeafError Note :=
  match p i with
  | some n => .ok n
  | none => decodeLeaf i (s.point i)

end Ghost.PageCommit
