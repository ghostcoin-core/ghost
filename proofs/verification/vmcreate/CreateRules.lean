import CreateTable

namespace Ghost.VMCreate

open Ghost.VMFlow

inductive Method where
  | plain | salted
  deriving DecidableEq, Repr

def Method.byte : Method → Nat
  | .plain => plainOp
  | .salted => saltedOp

def Method.arity : Method → Nat
  | .plain => 3
  | .salted => 4

def Method.op (k : Method) : VMMemory.Op :=
  ⟨k.byte,32000,.region 1 2,.init 2 (if k = .plain then 2 else 8)⟩

def charge (k : Method) (s : Machine) :=
  VMMemory.charge k.op (VMMemory.back s.vm.stack) {} s.mem s.gas

def expanded (k : Method) (s : Machine) :=
  VMMemory.resizeData s.bytes (charge k s).mem.bytes

def bill (k : Method) (s : Machine) :=
  VMMemory.required k.op (VMMemory.back s.vm.stack) {} s.mem

def reserve (k : Method) (s : Machine) := (charge k s).gas / reserveDivisor

structure Request where
  kind : Method
  value : Nat
  gas : Nat
  input : List UInt8
  salt : Option Nat
  deriving DecidableEq, Repr

def request (k : Method) (s : Machine) : Request :=
  let a := VMMemory.back s.vm.stack
  ⟨k,a 0,(charge k s).gas - reserve k s,
    VMCalls.readIn (expanded k s) (VMMemory.low (a 1)) (VMMemory.low (a 2)),
    if k = .salted then some (a 3) else none⟩

structure Account where
  balance : Nat := 0
  nonce : Nat := 0
  code : List UInt8 := []
  deriving DecidableEq, Repr, Inhabited

-- The destination is the observed result of the address callback.
-- No encoding, hashing or uniqueness property is used.
structure Context where
  address : Nat
  nonce : Nat
  balance : Nat
  initial : Option Account
  deriving DecidableEq, Repr

def Context.prior (c : Context) := c.initial.getD {}

def Context.occupied (c : Context) :=
  c.prior.nonce != 0 || !c.prior.code.isEmpty

inductive Exit where
  | funds | nonce | collision
  | deployed | reverted | exception | oversized | prefix | unpaid
  deriving DecidableEq, Repr

def Exit.entered : Exit → Bool
  | .funds | .nonce | .collision => false
  | _ => true

def Exit.touched : Exit → Bool
  | .funds | .nonce => false
  | _ => true

structure Reply where
  reason : Exit
  gas : Nat
  data : List UInt8 := []
  events : List Event := []
  deriving DecidableEq, Repr

def Reply.word (c : Context) (r : Reply) := if r.reason = .deployed then c.address else 0
def Reply.buffer (r : Reply) := if r.reason = .reverted then r.data else []

-- The constructor receives the selected bytes as code and empty calldata.
def Request.program (q : Request) : Program := {code:=q.input, value:=q.value}

-- The replay profile leaves persistent writes to the creation host.
def passive (b : Nat) :=
  [0,25,52,54,55,56,57,61,62,80,81,82,83,89,90,243,253,254].contains b ||
    (95 ≤ b && b ≤ 159)

def localCode (p : Program) : Bool :=
  (List.range p.code.length).all fun pc =>
    !VMStack.isInstruction p.code pc || passive (VMStack.getOp p.code pc)

def settleCode (gas : Nat) (bytes : List UInt8) (events : List Event) : Reply :=
  if bytes.length > maximumCode then ⟨.oversized,0,bytes,events⟩
  else if bytes.head? = some bannedPrefix then ⟨.prefix,0,bytes,events⟩
  else if bytes.length * deposit ≤ gas then ⟨.deployed,gas-bytes.length*deposit,bytes,events⟩
  else ⟨.unpaid,0,bytes,events⟩

def settleRun (tr : Trace) : Reply :=
  if tr.halt.why.success then settleCode tr.halt.gas tr.halt.output tr.events
  else if tr.halt.why = .reverted then ⟨.reverted,tr.halt.gas,tr.halt.output,tr.events⟩
  else ⟨.exception,0,[],tr.events⟩

def runInit (q : Request) : Option Reply :=
  if q.input.isEmpty then some ⟨.deployed,q.gas,[],[]⟩
  else if localCode q.program && supported q.program &&
      q.input.length+32 < 2^63 && q.gas < 2^63 then
    (run q.program (q.gas+1) (start q.program q.gas)).map settleRun
  else none

def host (c : Context) (q : Request) : Option Reply :=
  if c.balance < q.value then some ⟨.funds,q.gas,[],[]⟩
  else if c.nonce+1 ≥ 2^64 then some ⟨.nonce,q.gas,[],[]⟩
  else if c.occupied then some ⟨.collision,0,[],[]⟩
  else runInit q

def resumed (k : Method) (s : Machine) (r : Reply) : Machine :=
  {s with
    gas:=reserve k s + r.gas, mem:=(charge k s).mem,
    bytes:=expanded k s, response:=r.buffer}

def fee (k : Method) (s : Machine) (r : Reply) :=
  bill k s + ((request k s).gas - r.gas)

structure Attempt where
  input : Request
  response : Reply
  deriving DecidableEq, Repr

structure Dispatch where
  next : Step
  cost : Nat
  attempt : Option Attempt := none

def reject (s : Machine) (why : Reason) : Dispatch := ⟨endFrame s why,s.gas,none⟩

def resumeChild (p : Program) (c : Context) (k : Method) (s : Machine) (r : Reply) : Dispatch :=
  ⟨advance p (resumed k s r) (r.word c),fee k s r,some ⟨request k s,r⟩⟩

def create (p : Program) (c : Context) (k : Method) (s : Machine) : Option Dispatch :=
  match (charge k s).status with
  | .overflow => some (reject s .gasOverflow)
  | .outOfGas => some (reject s .noGas)
  | .enter => (host c (request k s)).map (resumeChild p c k s)

def method (op : Nat) : Option Method :=
  if op = plainOp then some .plain else if op = saltedOp then some .salted else none

def dispatch (p : Program) (c : Context) (s : Machine) : Option Dispatch :=
  match method (opcode p s) with
  | none => some ⟨step p s,price p s,none⟩
  | some k =>
    match VMStack.nodeGate (row (opcode p s)) {} s.vm.stack.length with
    | .under .. => some (reject s .underflow)
    | .over .. => some (reject s .overflow)
    | .forbidden .. => none
    | .execute => create p c k s

-- For the single-creation profile no other handler reads or writes the
-- creator or destination accounts. Checked traces have at most one attempt.
def parentCode (p : Program) :=
  (List.range p.code.length).all fun pc =>
    let b := VMStack.getOp p.code pc
    !VMStack.isInstruction p.code pc || (method b).isSome || passive b

end Ghost.VMCreate
