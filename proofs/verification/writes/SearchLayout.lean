-- Generated from the ordered search and predecessor helpers.
import SlotLayout

namespace Ghost.Writes.Search
open Ghost.Writes.IndexSlots

def width : Nat := 256

def turn (key i : Nat) : Bool :=
  ((key >>> (8 * (31 - i / 8))) % 256).testBit (7 - i % 8)

def scanning (a b : Bool) : Bool := a == b
def advance (i d : Nat) : Bool := decide (i < d)
def fromSubtree (dir : Bool) : Bool := dir
def skip (dir : Bool) : Bool := !dir
def spent (found key : Nat) : Bool := found == key
def repeatWalk (duplicate : Bool) : Bool := duplicate
def start : Coordinate := .indexRoot
def child (id : Nat) (dir : Bool) : Coordinate := .branch id (childField + dir.toNat)
def rightmost (_left right : α) : α := right
def earlier (left _right : α) : α := left

end Ghost.Writes.Search
