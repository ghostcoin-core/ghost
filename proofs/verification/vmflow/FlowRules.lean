import FlowTable

namespace Ghost.VMFlow

open Ghost.VMMemory (back low useGas)
open Ghost.VMCalls (copyOut readIn)

def modulus := 2^256

-- Big-endian words and right-padded reads of calldata or code.
def encode : Nat → Nat → List UInt8
  | 0,_ => []
  | n+1,x => encode n (x/256) ++ [UInt8.ofNat x]

def padded (xs : List UInt8) (offset size : Nat) :=
  let slice := (xs.drop offset).take size
  slice ++ List.replicate (size - slice.length) 0

def truth (b : Bool) : Nat := if b then 1 else 0

-- All scalar inputs arrive in stack order. Signed operations use fixed
-- 256-bit two's complement. ADDMOD and MULMOD keep the full intermediate.
def bits (x : Nat) := BitVec.ofNat 256 x

def signWidth (byte : Nat) := 8 * (min byte 31 + 1)

def scalarWord (op : Scalar) (x y z : Nat) : Nat :=
  match op with
  | .sdiv => ((bits x).sdiv (bits y)).toNat
  | .smod => if y = 0 then 0 else ((bits x).srem (bits y)).toNat
  | .addmod => if z = 0 then 0 else (x+y)%z
  | .mulmod => if z = 0 then 0 else (x*y)%z
  | .signExtend => (((bits y).setWidth (signWidth x)).signExtend 256).toNat
  | .slt => truth (decide ((bits x).toInt < (bits y).toInt))
  | .sgt => truth (decide ((bits x).toInt > (bits y).toInt))
  | .sar => ((bits y).sshiftRight (min x 256)).toNat

def requested (height index : Nat) : Bool :=
  let lower := if height < 257 then 0 else height-256
  decide (index < 2^64 ∧ lower ≤ index ∧ index < height)

def previous (c : Context) (index : Nat) :=
  let height := low c.number
  if requested height index then c.history[height-index-1]?.getD 0 else 0

-- This public entry is a top-level CALL. No instruction in this profile
-- installs child return data while execution continues.
def sourceWord (p : Program) (index : Nat) : Source → Nat
  | .address => p.context.address
  | .origin | .caller => p.context.sender
  | .gasPrice => p.context.gasPrice
  | .returnSize => 0
  | .blockHash => previous p.context index
  | .coinbase => p.context.coinbase
  | .timestamp => p.context.timestamp
  | .number => p.context.number
  | .difficulty => p.context.difficulty
  | .gasLimit => p.context.gasLimit
  | .chainID => p.context.chainID
  | .selfBalance => p.context.balance + p.value
  | .baseFee => p.context.baseFee

-- PUSH, DUP, SWAP and PC use the results already calculated by VMStack.
-- The remaining supplied word is computed from the actual operands.
def flatWord (p : Program) (s : Machine) (left : Nat) (op : Flat) : Nat :=
  let x := back s.vm.stack 0
  let y := back s.vm.stack 1
  match op with
  | .stack | .jump | .jumpi | .pc | .tstore => 0
  | .scalar action => scalarWord action x y (back s.vm.stack 2)
  | .source field => sourceWord p x field
  | .gas => left
  | .msize => s.mem.bytes
  | .codeSize => p.code.length
  | .callValue => p.value
  | .inputSize => p.data.length
  | .inputWord => if x < 2^64 then VMStack.numeric (padded p.data x 32) else 0
  | .tload => lookup x s.world.transient
  | .add => (x+y) % modulus
  | .mul => (x*y) % modulus
  | .sub => (x+modulus-y) % modulus
  | .div => x / y
  | .mod => if y = 0 then 0 else x % y
  | .lt => truth (decide (x < y))
  | .gt => truth (decide (x > y))
  | .eq => truth (decide (x = y))
  | .iszero => truth (decide (x = 0))
  | .and => x &&& y
  | .or => x ||| y
  | .xor => x ^^^ y
  | .not => modulus - 1 - x
  | .byte => if x < 32 then (y >>> (8*(31-x))) % 256 else 0
  | .shl => if x < 256 then (y <<< x) % modulus else 0
  | .shr => if x < 256 then y >>> x else 0

def flatWorld (s : Machine) (op : Flat) : World :=
  if op = .tstore then
    {s.world with transient := (back s.vm.stack 0,back s.vm.stack 1) :: s.world.transient}
  else s.world

def advance (p : Program) (s : Machine) (value : Nat) : Step :=
  match VMStack.resume p.code {} s.vm value with
  | some vm => .next {s with vm}
  | none => endFrame s .badJump

def ordinary (p : Program) (s : Machine) (op : Flat) (fee : Nat) : Step :=
  match useGas s.gas fee with
  | none => endFrame s .noGas
  | some left => advance p {s with gas := left, world := flatWorld s op} (flatWord p s left op)

def loadSlot (p : Program) (s : Machine) : Step :=
  let key := back s.vm.stack 0
  let cost := if key ∈ s.world.warm then VMCalls.warmRead else VMCalls.coldLoad
  match useGas s.gas cost with
  | none => endFrame s .noGas
  | some left =>
    let slot := focus p key s.world.slots
    advance p {s with gas := left, world := warm s.world key} slot.cell.current

def storeSlot (p : Program) (s : Machine) : Step :=
  let key := back s.vm.stack 0
  let value := back s.vm.stack 1
  let slot := focus p key s.world.slots
  match VMCalls.checkStore s.gas slot.cell.original slot.cell.current value (decide (key ∈ s.world.warm)) with
  | none => endFrame s .noGas
  | some price =>
    match price.update s.world.counter with
    | none => endFrame s .counterGuard
    | some counter =>
      let temp := {warm s.world key with counter}
      match useGas s.gas price.cost with
      | none => endFrame {s with world := temp} .noGas
      | some left =>
        let world := {temp with slots := slot.write key value}
        advance p {s with gas := left, world} 0

def sourceOffset (n : Nat) := if n < 2^64 then n else 2^64-1

-- RETURNDATACOPY checks both 64-bit conversions before slicing the
-- return buffer. Its destination was checked while charging for memory.
def returnFits (length offset count : Nat) : Bool :=
  let last := (offset + count) % modulus
  decide (offset < 2^64 ∧ last < 2^64 ∧ last ≤ length)

def copyReturn (buf mem : List UInt8) (dst src count : Nat) : Option (List UInt8) :=
  if returnFits buf.length src count then
    some (copyOut mem ((buf.drop src).take count) (low dst) (low count))
  else none

def Mem.topics : Mem → Option Nat
  | .log0 => some 0 | .log1 => some 1 | .log2 => some 2
  | .log3 => some 3 | .log4 => some 4
  | _ => none

def payloadAt (count : Nat) (a : VMMemory.Args) (data : List UInt8) : Payload :=
  ⟨(List.range count).map (fun i => a (i+2)),readIn data (low (a 0)) (low (a 1))⟩

def emit (op : Mem) (a : VMMemory.Args) (data : List UInt8) (w : World) : World :=
  {w with logs := match op.topics with
    | none => w.logs
    | some n => w.logs ++ [payloadAt n a data]}

def writeMem (p : Program) (op : Mem) (a : VMMemory.Args) (m : List UInt8) : List UInt8 :=
  match op with
  | .returnCopy => (copyReturn [] m (a 0) (a 1) (a 2)).getD m
  | .store => copyOut m (encode 32 (a 1)) (low (a 0)) 32
  | .store8 => m.set (low (a 0)) (UInt8.ofNat (low (a 1)))
  | .move => copyOut m (readIn m (low (a 1)) (low (a 2))) (low (a 0)) (low (a 2))
  | .dataCopy | .codeCopy =>
    let source := if op = .dataCopy then p.data else p.code
    copyOut m (padded source (sourceOffset (a 1)) (low (a 2))) (low (a 0)) (low (a 2))
  | _ => m

def terminal (op : Mem) : Bool := op = .ret || op = .revert

def memory (p : Program) (s : Machine) (op : Mem) : Step :=
  let a := back s.vm.stack
  let charged := VMMemory.charge (memoryOp op) a {} s.mem s.gas
  match charged.status with
  | .outOfGas => endFrame s .noGas
  | .overflow => endFrame s .gasOverflow
  | .enter =>
    let bytes := VMMemory.resizeData s.bytes charged.mem.bytes
    let ready := {s with bytes, gas := charged.gas, mem := charged.mem}
    if terminal op then
      endFrame ready (if op = .ret then .returned else .reverted) (readIn bytes (low (a 0)) (low (a 1)))
    else if op = .returnCopy ∧ ¬returnFits 0 (a 1) (a 2) then
      endFrame ready .returnBounds
    else
      let result := if op = .load then VMStack.numeric (readIn bytes (low (a 0)) 32) else 0
      advance p {ready with bytes := writeMem p op a bytes, world := emit op a bytes s.world} result

def execute (p : Program) (s : Machine) : Instruction → Step
  | .plain op cost => ordinary p s op cost
  | .load => loadSlot p s
  | .store => storeSlot p s
  | .sized op => memory p s op
  | .stop => endFrame s .stop
  | .invalid => endFrame s .invalid
  | .outside => endFrame s .unsupported

-- The ordinary profile has no frozen gate or early abort.
def step (p : Program) (s : Machine) : Step :=
  let opcode := VMStack.getOp p.code s.vm.pc
  match VMStack.nodeGate (row opcode) {} s.vm.stack.length with
  | .under .. => endFrame s .underflow
  | .over .. => endFrame s .overflow
  | .forbidden .. => endFrame s .unsupported
  | .execute => execute p s (decode opcode)

def run (p : Program) : Nat → Machine → Option Trace
  | 0,_ => none
  | fuel+1,s =>
    match step p s with
    | .halt h => some ⟨[event p s],h⟩
    | .next t => (run p fuel t).map fun x => {x with events := event p s :: x.events}

end Ghost.VMFlow
