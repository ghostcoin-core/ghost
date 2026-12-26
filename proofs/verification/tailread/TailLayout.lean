-- Generated from the typed restore run bounds, comparisons and entry fields.
import PageLease
import HistoryCoverage

namespace Ghost.TailRead
open Ghost.SnapshotPages Ghost.HistoryFrame

def pageWidth : Nat := 4096
def threshold : Nat := 8
def tagWidth : Nat := 3
def positionLimit : Nat := 2^32
def lastTree : Nat := 2^64 - 1

def marker (k : Nat) := decide (k = 2 ∨ k = 3)
def isTree (k : Nat) := decide (k = 0 ∨ k = 1)
def known (k : Nat) := isTree k || marker k

def slotLimit (first : Slot) (length : Nat) :=
  min length (pageWidth - first.position % pageWidth)

def consecutive (first : Slot) (j : Nat) : Slot :=
  ⟨first.kind,first.tree,first.position+j⟩

-- Number of additional slots accepted starting at offset j.
def additional (first : Slot) (limit j : Nat) : List Slot → Nat
  | [] => 0
  | x::xs =>
    if j < limit ∧ x = consecutive first j then
      additional first limit (j+1) xs + 1
    else 0

def runSize (first : Slot) (rest : List Slot) :=
  additional first (slotLimit first (rest.length+1)) 1 rest + 1

def useScan (count : Nat) (disk : Bool) := decide (count ≥ threshold) && disk

def checksPage (count : Nat) := decide (count % pageWidth = 0)
def pageOf (pos : Nat) := pos / pageWidth

def badRollover (k index entries : Nat) :=
  decide (index = lastTree) || (isTree k && decide (entries > 0))

def outOfOrder (s : Slot) (index count : Nat) :=
  decide (s.tree ≠ index ∨ s.position ≠ count)

structure Entry where
  index : Nat
  position : Nat
  leaf : Bytes
  tag : Bytes
  deriving DecidableEq

def entry (s : Slot) (n : Note) : Entry :=
  ⟨s.tree,s.position,n.leaf,n.payload.take tagWidth⟩

def otherHeight (actual want : Nat) := decide (actual ≠ want)

end Ghost.TailRead
