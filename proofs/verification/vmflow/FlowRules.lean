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

-- The top-level return buffer starts empty.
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

def sourceAt (p : Program) (s : Machine) (index : Nat) (field : Source) :=
  if field = .returnSize then s.response.length else sourceWord p index field

-- PUSH, DUP, SWAP and PC use the results already calculated by VMStack.
-- The remaining supplied word is computed from the actual operands.
def flatWord (p : Program) (s : Machine) (left : Nat) (op : Flat) : Nat :=
  let x := back s.vm.stack 0
  let y := back s.vm.stack 1
  match op with
  | .stack | .jump | .jumpi | .pc | .tstore => 0
  | .scalar action => scalarWord action x y (back s.vm.stack 2)
  | .source field => sourceAt p s x field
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

def flagged (threshold : Option Nat) (gas : Nat) : Bool :=
  threshold.any fun cutoff => decide (gas ≤ cutoff)

def interrupted (p : Program) (s : Machine) (op : Flat) : Bool :=
  flagged p.cancelAt s.gas && (op == .jump || op == .jumpi)

def ordinary (p : Program) (s : Machine) (op : Flat) (fee : Nat) : Step :=
  match useGas s.gas fee with
  | none => endFrame s .noGas
  | some left =>
    -- Both jump handlers check the abort flag before popping. The
    -- interpreter translates their stop token into a successful halt.
    if interrupted p s op then endFrame {s with gas := left} .stop
    else advance p {s with gas := left, world := flatWorld s op} (flatWord p s left op)

-- EXP reads its base from the top of the stack and prices the next
-- word by the number of bytes in its unsigned representation.
def byteLength (n : Nat) := if n = 0 then 0 else (n.log2+1+7)/8

def expPrice (word : Nat) := expBase + expByte * byteLength (word % modulus)

-- Keep every intermediate in one VM word. The fuel is the number of
-- exponent bits remaining. This also evaluates full-width operands.
def powerLoop : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | n+1, base, ex, acc =>
    if ex = 0 then acc else
      powerLoop n ((base*base)%modulus) (ex/2)
        (if ex%2 = 0 then acc else (acc*base)%modulus)

def powerWord (base ex : Nat) := powerLoop 256 (base%modulus) (ex%modulus) 1

def exponentiate (p : Program) (s : Machine) : Step :=
  let base := back s.vm.stack 0
  let ex := back s.vm.stack 1
  match useGas s.gas (expPrice ex) with
  | none => endFrame s .noGas
  | some gas => advance p {s with gas} (powerWord base ex)

def lowAddress (word : Nat) := word % 2^160

def owner (s : Machine) := lowAddress (back s.vm.stack 0)

def lookupPeer (p : Program) (address : Nat) : Peer :=
  (p.peers.lookup address).getD {label := p.context.emptyCode}

-- The sender nonce and prepayment are already reflected in the supplied
-- state. Apply the actual transfer before allowing any opcode to read it.
def visible (p : Program) (address : Nat) : Peer :=
  let prior := lookupPeer p address
  if address = p.context.address then
    {prior with balance := p.context.balance+p.value, code := p.code}
  else if address = p.context.sender then
    {prior with balance := prior.balance-p.value}
  else prior

def Peer.empty (peer : Peer) (emptyCode : Nat) : Bool :=
  decide (peer.nonce = 0 ∧ peer.balance = 0 ∧ peer.label = emptyCode)

def queryValue (p : Program) (address : Nat) (q : Query) : Nat :=
  let peer := visible p address
  match q with
  | .balance => peer.balance
  | .size => peer.code.length
  | .hash => if peer.empty p.context.emptyCode then 0 else peer.label

def addressPrice (w : World) (address : Nat) : Nat :=
  if address ∈ w.addresses then warmPrice else coldPrice

def mark (w : World) (address : Nat) : World :=
  {w with addresses := address :: w.addresses}

def inspectAccount (p : Program) (s : Machine) (q : Query) : Step :=
  let address := owner s
  match useGas s.gas (addressPrice s.world address) with
  | none => endFrame s .noGas
  | some gas =>
    advance p {s with gas, world := mark s.world address} (queryValue p address q)

-- EIP-6780 applied to an existing contract. No later opcode can read
-- the balances after a successful release. The terminal journal applies
-- the debit and credit at the beneficiary carried by the stop result.
def releasePrice (p : Program) (s : Machine) :=
  let b := owner s
  let access := if b ∈ s.world.addresses then 0 else coldPrice
  let create := if (visible p b).empty p.context.emptyCode ∧ p.context.balance+p.value ≠ 0
    then releaseCreate else 0
  releaseBase + (access + create)

def blockedRelease (p : Program) (b : Nat) :=
  decide (p.context.balance+p.value ≠ 0 ∧ b ∈ p.policies)

def releaseFunds (p : Program) (s : Machine) : Step :=
  if s.gas < releaseBase then endFrame s .noGas
  else
    let b := owner s
    let probed := {s with world := mark s.world b}
    match useGas s.gas (releasePrice p s) with
    | none => endFrame probed .noGas
    | some gas =>
      if blockedRelease p b then endFrame {probed with gas} .policy
      else endFrame {probed with gas} (.released b)

-- The memory schedule consults this bit only on EXTCODECOPY.
def accessContext (s : Machine) : VMMemory.Context :=
  {warm := decide (owner s ∈ s.world.addresses)}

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

def digestInput (a : VMMemory.Args) (data : List UInt8) :=
  readIn data (low (a 0)) (low (a 1))

def digestWord (p : Program) (xs : List UInt8) := p.digest xs % modulus

def afterMemory (op : Mem) (a : VMMemory.Args) (data : List UInt8) (w : World) : World :=
  {emit op a data w with
    addresses := if op = .extCopy then lowAddress (a 0) :: w.addresses else w.addresses
    requests := if op = .digest then w.requests ++ [digestInput a data] else w.requests}

def externalBytes (p : Program) (a : VMMemory.Args) :=
  padded (visible p (lowAddress (a 0))).code (sourceOffset (a 2)) (low (a 3))

def writeMem (p : Program) (op : Mem) (a : VMMemory.Args) (m : List UInt8)
    (response : List UInt8 := []) : List UInt8 :=
  match op with
  | .extCopy => copyOut m (externalBytes p a) (low (a 1)) (low (a 3))
  | .returnCopy => (copyReturn response m (a 0) (a 1) (a 2)).getD m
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
  let charged := VMMemory.charge (memoryOp op) a (accessContext s) s.mem s.gas
  match charged.status with
  | .outOfGas => endFrame s .noGas
  | .overflow => endFrame s .gasOverflow
  | .enter =>
    let bytes := VMMemory.resizeData s.bytes charged.mem.bytes
    let ready := {s with bytes, gas := charged.gas, mem := charged.mem}
    if terminal op then
      endFrame ready (if op = .ret then .returned else .reverted) (readIn bytes (low (a 0)) (low (a 1)))
    else if op = .returnCopy ∧ ¬returnFits s.response.length (a 1) (a 2) then
      endFrame ready .returnBounds
    else
      let result := if op = .load then VMStack.numeric (readIn bytes (low (a 0)) 32)
        else if op = .digest then digestWord p (digestInput a bytes) else 0
      advance p {ready with bytes := writeMem p op a bytes s.response, world := afterMemory op a bytes s.world} result

section Calls
open Ghost.VMCalls (Site Kind Parent Target Child Returned Resume grant debit
  address amount callee dispatch inputs finish settleChild snapshots)

def callSite (p : Program) (s : Machine) (k : Kind) : Site :=
  let a := back s.vm.stack
  let b := address a
  ⟨k,a,⟨decide (b ∈ s.world.addresses),(visible p b).empty p.context.emptyCode⟩,s.mem,s.gas⟩

def caller (p : Program) : Parent :=
  ⟨1,p.context.address,p.context.sender,p.value,false,false⟩

def target (p : Program) (site : Site) : Target :=
  let b := address site.args
  {policy := decide (b ∈ p.policies)
   canPay := decide (amount site.kind site.args ≤ p.context.balance+p.value)
   present := (p.peers.lookup b).isSome || b == p.context.sender || b == p.context.address
   code := !(visible p b).code.isEmpty}

def route (p : Program) (site : Site) :=
  dispatch site.kind (caller p) (target p site) site.args

-- A real child cannot return more than its grant. Bound arbitrary
-- supplied observations for totality. Exactness for a well-formed
-- observation is proved separately and checked on replay.
def childAt (p : Program) (s : Machine) (site : Site) : Child :=
  let x := p.children[s.world.contacts.length]?.getD ⟨.exception,0,[]⟩
  {x with left := min x.left (grant site)}

def returned (p : Program) (s : Machine) (site : Site) : Returned :=
  (settleChild (grant site) (childAt p s site) (route p site)).getD ⟨none,0,[]⟩

def expanded (s : Machine) (site : Site) :=
  VMMemory.resizeData s.bytes (debit site).mem.bytes

def contact (p : Program) (s : Machine) (site : Site) : Contact :=
  let c := callee site.kind (caller p) (target p site) site.args
  let r := returned p s site
  ⟨site.kind,p.context.address,address site.args,grant site,c.value,
    inputs site.kind site.args (expanded s site),
    ⟨r.result.getD .exception,r.credit,r.data⟩⟩

def returnedWorld (p : Program) (s : Machine) (site : Site) : World :=
  {mark s.world (address site.args) with
    contacts := if snapshots (route p site) then s.world.contacts ++ [contact p s site]
      else s.world.contacts}

def reply (p : Program) (s : Machine) (site : Site) : Resume :=
  finish site.kind site.args (debit site) (expanded s site) (returned p s site)

def resumedFrame (p : Program) (s : Machine) (site : Site) :=
  let out := reply p s site
  {s with
    gas := out.gas, bytes := out.memory, mem := (debit site).mem,
    response := out.returnData, world := returnedWorld p s site}

def invoke (p : Program) (s : Machine) (k : Kind) : Step :=
  let site := callSite p s k
  match (debit site).status with
  | .outOfGas => endFrame s .noGas
  | .overflow => endFrame s .gasOverflow
  | .enter => advance p (resumedFrame p s site) (reply p s site).flag

def callPrice (p : Program) (s : Machine) (k : Kind) : Nat :=
  let site := callSite p s k
  grant site - (returned p s site).credit + VMCalls.net site

end Calls

def execute (p : Program) (s : Machine) : Instruction → Step
  | .plain op cost => ordinary p s op cost
  | .inspect q => inspectAccount p s q
  | .invoke k => invoke p s k
  | .exponent => exponentiate p s
  | .release => releaseFunds p s
  | .load => loadSlot p s
  | .store => storeSlot p s
  | .sized op => memory p s op
  | .stop => endFrame s .stop
  | .invalid => endFrame s .invalid
  | .outside => endFrame s .unsupported

-- The launch profile has no frozen gate. Stack checks precede the
-- debit and any handler-level cancellation check.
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
