-- Generated from the expansion constraints and wire messages.
import HintValues

namespace Ghost.Expand
open Ghost.Hint

def cutoff : Int := 8380417
def capacity : Nat := 256
def rowCount : Nat := 35

structure Cells where
  data : Row
  products : Row
  nz : Int
  inv : Int
  act : Int
  endBit : Int
  aux : Int
  after : Int

def readAt (r : Row) (j : Nat) : Cells :=
  let p := 192 + 15*j
  ⟨fun i => r (24*j+i),fun i => r (p+i),r (p+9),r (p+10),r (p+11),r (p+12),r (p+13),r (p+14)⟩

def low (d : Cells) := packed d.data 0 13
def top (d : Cells) := d.products
def value (d : Cells) := packed d.data 0 23
def bitTest (x : Int) := x*(x-1) % (modulus : Int) = 0

structure Constraints (d : Cells) (count done : Int) : Prop where
  bits : ∀ i < 24, bitTest (d.data i)
  initial : (top d 0 - d.data 13 * d.data 14) % (modulus : Int) = 0
  progress : ∀ i < 8, (top d (i+1) - top d i * d.data (15+i)) % (modulus : Int) = 0
  nonzero : bitTest d.nz
  finished : bitTest d.after
  lowZero : (low d * (1 - d.nz)) % (modulus : Int) = 0
  lowPositive : (d.nz * ((low d * d.inv) - 1)) % (modulus : Int) = 0
  send : (d.act - ((1 - (top d 8 * d.nz)) * (1 - done))) % (modulus : Int) = 0
  lastZero : ((count - 255) * d.endBit) % (modulus : Int) = 0
  lastOne : ((d.endBit - 1) + ((count - 255) * d.aux)) % (modulus : Int) = 0
  update : ((d.after - done) - (d.act * d.endBit)) % (modulus : Int) = 0

def index (r : Row) : Nat → Int
  | 0 => r 312
  | j+1 => index r j + (readAt r j).act

def flag (r : Row) : Nat → Int
  | 0 => r 313
  | j+1 => (readAt r j).after

structure RowEquations (r p : Row) : Prop where
  startBit : bitTest (r 313)
  startCount : p 4 * r 312 % (modulus : Int) = 0
  startDone : p 4 * r 313 % (modulus : Int) = 0
  steps : ∀ j < 8, Constraints (readAt r j) (index r j) (flag r j)
  completed : p 5 * (1 - flag r 8) % (modulus : Int) = 0

def candidateMessage (r p : Row) (j : Nat) :=
  ((p 3 + index r j) % (modulus : Int),value (readAt r j),(readAt r j).act)

def lanePart (r : Row) (j i : Nat) := packed r (64*j+16*i) 16
def laneMessage (r p : Row) (j : Nat) := (p j,lanePart r j,p 6)
def beforeMessage (r p : Row) := (p 7,index r 0,flag r 0,p 9)
def afterMessage (r p : Row) := (p 8,index r 8 % (modulus : Int),flag r 8,p 10)

def padAux : Int := 1547451453
def padding (i : Nat) : Int :=
  if i = 313 then 1 else if 192 ≤ i ∧ i < 312 then
    if (i-192)%15 = 13 then padAux else if (i-192)%15 = 14 then 1 else 0
  else 0

end Ghost.Expand
