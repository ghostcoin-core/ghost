-- Generated from the block reader with synthetic input.
import PaymentBatch

namespace Ghost.Display

def limits : Nat × Nat × Nat := (64, 4096, 16777216)

def idRows : List (List Nat × Bool) :=
  [([1,2,3],true),
   ([3,2,1],true),
   ([2,3,1],true),
   ([1,2],false),
   ([2,2,1],false),
   ([1,4,3],false),
   ([0,1,2],false),
   ([1,2,3,4],false)]

def costRows : List (List Nat × Nat × Option Nat) :=
  [([3,4,5,1,2],15,(some 0)),
   ([3,4,5,1,2],15,(some 0)),
   ([3,4,5,1,2],14,none),
   ([3,4,5,1,2],16,(some 1)),
   ([1,0],3,none),
   ([1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3],132,(some 0)),
   ([1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3],131,none)]

end Ghost.Display
