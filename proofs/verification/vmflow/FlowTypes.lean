import CallRefund
import CallStack
import Settlement

namespace Ghost.VMFlow

-- Inputs visible to a top-level public CALL. Addresses denote their
-- numeric values. The history starts at the parent of the current block.
structure Context where
  address : Nat := 0
  sender : Nat := 0
  balance : Nat := 0
  gasPrice : Nat := 0
  coinbase : Nat := 0
  timestamp : Nat := 0
  number : Nat := 0
  difficulty : Nat := 0
  gasLimit : Nat := 0
  chainID : Nat := 0
  baseFee : Nat := 0
  history : List Nat := []
  transaction : Nat := 0
  txIndex : Nat := 0
  firstLog : Nat := 0
  blockHash : Nat := 0
  emptyCode : Nat := 0
  natives : List Nat := []

inductive Scalar where
  | sdiv | smod | addmod | mulmod | signExtend | slt | sgt | sar
  deriving DecidableEq, Repr

inductive Source where
  | address | origin | caller | gasPrice | returnSize | blockHash | coinbase | timestamp
  | number | difficulty | gasLimit | chainID | selfBalance | baseFee
  deriving DecidableEq, Repr

-- Immutable projection of ordinary account fields after prepayment
-- and the sender nonce update, before the frame value transfer. Code
-- identities are supplied opaque labels from the StateDB reader.
structure Peer where
  balance : Nat := 0
  nonce : Nat := 0
  code : List UInt8 := []
  label : Nat := 0
  deriving DecidableEq, Repr

inductive Query where
  | balance | size | hash
  deriving DecidableEq, Repr

-- Frame-local bytecode, immutable input and committed storage. A missing
-- initial slot has value zero. Slots are represented by equality labels.
structure Program where
  code : List UInt8
  data : List UInt8 := []
  value : Nat := 0
  initial : List (Nat × Nat) := []
  warm : List Nat := []
  context : Context := {}
  peers : List (Nat × Peer) := []
  prepared : List Nat := []
  -- A supplied stable observation for each byte string. No hash
  -- implementation or property of the output is assumed here.
  digest : List UInt8 → Nat := fun _ => 0
  -- None is the ordinary execution profile. A threshold encodes the
  -- first event with a visible cancellation flag in a single frame.
  cancelAt : Option Nat := none
  -- Supplied membership of the policy registry during this frame.
  policies : List Nat := []
  -- Ordered observations of ordinary child returns. The caller
  -- independently computes the request, route, gas grant and replay.
  children : List VMCalls.Child := []

inductive Flat where
  | stack | jump | jumpi | pc | gas | msize | codeSize | callValue | inputSize | inputWord
  | add | mul | sub | div | mod | lt | gt | eq | iszero | and | or | xor | not | byte | shl | shr
  | tload | tstore
  | scalar (op : Scalar)
  | source (op : Source)
  deriving DecidableEq, Repr

inductive Mem where
  | load | store | store8 | move | dataCopy | codeCopy | ret | revert
  | digest | extCopy | returnCopy | log0 | log1 | log2 | log3 | log4
  deriving DecidableEq, Repr

inductive Instruction where
  | plain (action : Flat) (cost : Nat)
  | sized (action : Mem)
  | inspect (action : Query)
  | invoke (kind : VMCalls.Kind)
  | exponent | release
  | load | store | stop | invalid | outside
  deriving DecidableEq, Repr

structure Slot where
  key : Nat
  cell : VMCalls.Cell

structure Focus where
  pre : List Slot
  cell : VMCalls.Cell
  post : List Slot

-- Payloads survive memory overwrites. Identifiers are opaque equality
-- labels, including the current transaction and block hashes.
structure Payload where
  topics : List Nat
  data : List UInt8
  deriving DecidableEq, Repr

structure Log where
  address : Nat
  payload : Payload
  blockNumber : Nat
  transaction : Nat
  txIndex : Nat
  blockHash : Nat
  index : Nat
  deriving DecidableEq, Repr

-- CaptureEnter / CaptureExit use the code address, even for a child
-- executing in its caller's storage. The value is inherited on DELEGATECALL.
structure Contact where
  kind : VMCalls.Kind
  parent : Nat
  address : Nat
  gas : Nat
  value : Nat
  input : List UInt8
  child : VMCalls.Child
  deriving DecidableEq, Repr

-- This frame projection supports ordinary external executions with
-- no retained child writes or value transfers. Successful CALLCODE
-- and DELEGATECALL do not transfer their apparent value.
def Contact.allowed (x : Contact) : Bool :=
  decide (x.child.left ≤ x.gas ∧
    (x.kind = .call → x.child.result = .success → x.value = 0) ∧
    (x.child.result = .exception → x.child.left = 0))

structure World where
  slots : List Slot := []
  warm : List Nat := []
  transient : List (Nat × Nat) := []
  counter : Nat := 0
  logs : List Payload := []
  addresses : List Nat := []
  -- Passive tracing of the inputs supplied to the digest callback.
  requests : List (List UInt8) := []
  contacts : List Contact := []

structure Machine where
  vm : VMStack.State := {}
  gas : Nat
  mem : VMMemory.Memory := {}
  bytes : List UInt8 := []
  response : List UInt8 := []
  world : World := {}

inductive Reason where
  | stop | returned | reverted
  | released (beneficiary : Nat)
  | policy
  | underflow | overflow | invalid | badJump | noGas | gasOverflow | returnBounds
  -- Explicit exclusions from receipt semantics.
  | unsupported | counterGuard
  deriving DecidableEq, Repr

structure Halt where
  why : Reason
  gas : Nat
  world : World
  output : List UInt8 := []

inductive Step where
  | next (m : Machine)
  | halt (h : Halt)

structure Event where
  pc : Nat
  opcode : Nat
  gas : Nat
  depth : Nat
  top : Nat
  deriving DecidableEq, Repr

structure Trace where
  events : List Event
  halt : Halt

def start (p : Program) (gas : Nat) : Machine := {gas, world := {warm := p.warm, addresses := p.prepared}}

def lookup (a : Nat) (xs : List (Nat × Nat)) := (xs.lookup a).getD 0

def focus (p : Program) (key : Nat) (slots : List Slot) : Focus :=
  let pre := slots.takeWhile (fun s => s.key != key)
  match slots.dropWhile (fun s => s.key != key) with
  | [] =>
    let initial := lookup key p.initial
    ⟨pre,⟨initial,initial⟩,[]⟩
  | x :: post => ⟨pre,x.cell,post⟩

def Focus.write (f : Focus) (key value : Nat) : List Slot :=
  f.pre ++ ⟨key,f.cell.write value⟩ :: f.post

def warm (s : World) (key : Nat) := {s with warm := key :: s.warm}

def event (p : Program) (s : Machine) : Event :=
  ⟨s.vm.pc, VMStack.getOp p.code s.vm.pc, s.gas, s.vm.stack.length, VMMemory.back s.vm.stack 0⟩

def row (op : Nat) : VMStack.Row :=
  (VMStack.table[op]?).getD ⟨0,⟨0,0⟩,.invalid,[],[],false,false,false⟩

def endFrame (s : Machine) (why : Reason) (output : List UInt8 := []) : Step :=
  .halt ⟨why,s.gas,s.world,output⟩

end Ghost.VMFlow
