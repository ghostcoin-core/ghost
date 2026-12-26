-- Generated from the active Ghost instruction table.
import FlowTypes

namespace Ghost.VMFlow

def instructions : List Instruction := [
  .stop, .plain .add 3, .plain .mul 5, .plain .sub 3, .plain .div 5, .outside, .plain .mod 5, .outside,
  .outside, .outside, .outside, .outside, .invalid, .invalid, .invalid, .invalid,
  .plain .lt 3, .plain .gt 3, .outside, .outside, .plain .eq 3, .plain .iszero 3, .plain .and 3, .plain .or 3,
  .plain .xor 3, .plain .not 3, .plain .byte 3, .plain .shl 3, .plain .shr 3, .outside, .invalid, .invalid,
  .outside, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .outside, .outside, .outside, .outside, .plain .callValue 2, .plain .inputWord 3, .plain .inputSize 2, .sized .dataCopy,
  .plain .codeSize 2, .sized .codeCopy, .outside, .outside, .outside, .outside, .outside, .outside,
  .outside, .outside, .outside, .outside, .outside, .outside, .outside, .outside,
  .outside, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .plain .stack 2, .sized .load, .sized .store, .sized .store8, .load, .store, .plain .jump 8, .plain .jumpi 10,
  .plain .pc 2, .plain .msize 2, .plain .gas 2, .plain .stack 1, .plain .tload 100, .plain .tstore 100, .sized .move, .plain .stack 2,
  .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3,
  .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3,
  .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3,
  .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3,
  .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3,
  .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3,
  .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3,
  .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3, .plain .stack 3,
  .outside, .outside, .outside, .outside, .outside, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .outside, .outside, .outside, .sized .ret, .outside, .outside, .invalid, .invalid,
  .invalid, .invalid, .outside, .invalid, .invalid, .sized .revert, .invalid, .outside
]

def decode (op : Nat) : Instruction := instructions[op]?.getD .outside

def memoryOp : Mem → VMMemory.Op
  | .dataCopy => ⟨55,3,.region 0 2,.perWord 2 3 false⟩
  | .codeCopy => ⟨57,3,.region 0 2,.perWord 2 3 false⟩
  | .load => ⟨81,3,.fixed 0 32,.plain⟩
  | .store => ⟨82,3,.fixed 0 32,.plain⟩
  | .store8 => ⟨83,3,.fixed 0 1,.plain⟩
  | .move => ⟨94,3,.move 0 1 2,.perWord 2 3 false⟩
  | .ret => ⟨243,0,.region 0 1,.plain⟩
  | .revert => ⟨253,0,.region 0 1,.plain⟩

end Ghost.VMFlow
