-- Generated from the Ghost opcode table and memory callbacks.
import MemTypes

namespace Ghost.VMMemory

def ops : List Op := [
  ⟨0x20,30,.region 0 1,.perWord 1 6 false⟩,
  ⟨0x37,3,.region 0 2,.perWord 2 3 false⟩,
  ⟨0x39,3,.region 0 2,.perWord 2 3 false⟩,
  ⟨0x3c,100,.region 1 3,.perWord 3 3 true⟩,
  ⟨0x3e,3,.region 0 2,.perWord 2 3 false⟩,
  ⟨0x51,3,.fixed 0 32,.plain⟩,
  ⟨0x52,3,.fixed 0 32,.plain⟩,
  ⟨0x53,3,.fixed 0 1,.plain⟩,
  ⟨0x5e,3,.move 0 1 2,.perWord 2 3 false⟩,
  ⟨0xa0,0,.region 0 1,.events 1 0⟩,
  ⟨0xa1,0,.region 0 1,.events 1 1⟩,
  ⟨0xa2,0,.region 0 1,.events 1 2⟩,
  ⟨0xa3,0,.region 0 1,.events 1 3⟩,
  ⟨0xa4,0,.region 0 1,.events 1 4⟩,
  ⟨0xf0,32000,.region 1 2,.init 2 2⟩,
  ⟨0xf1,100,.pair 5 6 3 4,.invoke true true⟩,
  ⟨0xf2,100,.pair 5 6 3 4,.invoke true false⟩,
  ⟨0xf3,0,.region 0 1,.plain⟩,
  ⟨0xf4,100,.pair 4 5 2 3,.invoke false false⟩,
  ⟨0xf5,32000,.region 1 2,.init 2 8⟩,
  ⟨0xfa,100,.pair 4 5 2 3,.invoke false false⟩,
  ⟨0xfd,0,.region 0 1,.plain⟩
]

def pushGas : Nat → Option Nat
  | 95 => some 2
  | 96 => some 3
  | 97 => some 3
  | _ => none

def storeOp : Nat := 83
def copyOp : Nat := 94
def returnOp : Nat := 243

end Ghost.VMMemory
