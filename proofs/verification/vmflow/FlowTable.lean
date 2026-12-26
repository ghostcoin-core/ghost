-- Generated from the active Ghost instruction table.
import FlowTypes

namespace Ghost.VMFlow

def instructions : List Instruction := [
  .stop, .plain .add 3, .plain .mul 5, .plain .sub 3, .plain .div 5, .plain (.scalar .sdiv) 5, .plain .mod 5, .plain (.scalar .smod) 5,
  .plain (.scalar .addmod) 8, .plain (.scalar .mulmod) 8, .exponent, .plain (.scalar .signExtend) 5, .invalid, .invalid, .invalid, .invalid,
  .plain .lt 3, .plain .gt 3, .plain (.scalar .slt) 3, .plain (.scalar .sgt) 3, .plain .eq 3, .plain .iszero 3, .plain .and 3, .plain .or 3,
  .plain .xor 3, .plain .not 3, .plain .byte 3, .plain .shl 3, .plain .shr 3, .plain (.scalar .sar) 3, .invalid, .invalid,
  .sized .digest, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .plain (.source .address) 2, .inspect .balance, .plain (.source .origin) 2, .plain (.source .caller) 2, .plain .callValue 2, .plain .inputWord 3, .plain .inputSize 2, .sized .dataCopy,
  .plain .codeSize 2, .sized .codeCopy, .plain (.source .gasPrice) 2, .inspect .size, .sized .extCopy, .plain (.source .returnSize) 2, .sized .returnCopy, .inspect .hash,
  .plain (.source .blockHash) 20, .plain (.source .coinbase) 2, .plain (.source .timestamp) 2, .plain (.source .number) 2, .plain (.source .difficulty) 2, .plain (.source .gasLimit) 2, .plain (.source .chainID) 2, .plain (.source .selfBalance) 5,
  .plain (.source .baseFee) 2, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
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
  .sized .log0, .sized .log1, .sized .log2, .sized .log3, .sized .log4, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid, .invalid,
  .outside, .invoke .call, .invoke .callCode, .sized .ret, .invoke .delegate, .outside, .invalid, .invalid,
  .invalid, .invalid, .invoke .static, .invalid, .invalid, .sized .revert, .invalid, .release
]

def decode (op : Nat) : Instruction := instructions[op]?.getD .outside

def releaseBase : Nat := 5000

def releaseCreate : Nat := 25000

def expBase : Nat := 10

def expByte : Nat := 50

def warmPrice : Nat := 100

def coldPrice : Nat := 2600

def memoryOp : Mem → VMMemory.Op
  | .digest => ⟨32,30,.region 0 1,.perWord 1 6 false⟩
  | .dataCopy => ⟨55,3,.region 0 2,.perWord 2 3 false⟩
  | .codeCopy => ⟨57,3,.region 0 2,.perWord 2 3 false⟩
  | .extCopy => ⟨60,100,.region 1 3,.perWord 3 3 true⟩
  | .returnCopy => ⟨62,3,.region 0 2,.perWord 2 3 false⟩
  | .load => ⟨81,3,.fixed 0 32,.plain⟩
  | .store => ⟨82,3,.fixed 0 32,.plain⟩
  | .store8 => ⟨83,3,.fixed 0 1,.plain⟩
  | .move => ⟨94,3,.move 0 1 2,.perWord 2 3 false⟩
  | .log0 => ⟨160,0,.region 0 1,.events 1 0⟩
  | .log1 => ⟨161,0,.region 0 1,.events 1 1⟩
  | .log2 => ⟨162,0,.region 0 1,.events 1 2⟩
  | .log3 => ⟨163,0,.region 0 1,.events 1 3⟩
  | .log4 => ⟨164,0,.region 0 1,.events 1 4⟩
  | .ret => ⟨243,0,.region 0 1,.plain⟩
  | .revert => ⟨253,0,.region 0 1,.plain⟩

end Ghost.VMFlow
