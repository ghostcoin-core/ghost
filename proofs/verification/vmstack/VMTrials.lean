import VMRun

namespace Ghost.VMStack

def terminal : Handler → Exit
  | .halt => .halt
  | .invalid => .invalid
  | .revert => .revert
  | _ => .next

-- The fixture pushes zeros before each opcode. JUMP targets zero,
-- JUMPI falls through, and a terminal handler has no next counter.
def predict (r : Row) : Probe :=
  let low := r.declared.take
  let high := maximum r
  let left := (checked low r.accesses).getD (limit+1)
  let right := (checked (min limit high) r.accesses).getD (limit+1)
  let status := terminal r.handler
  let next := if status != .next || r.handler == .jump then 0 else low+2+widthOf r.handler
  ⟨r.code,low,high,r.frozen,r.constructor,r.external,left,right,status,next⟩

def testShuffle (r : Row) : List Shuffle :=
  match r.handler with
  | .dup _ | .swap _ =>
    [⟨r.code,execute ((List.range 17).map (·+1)) 0 r.accesses⟩]
  | _ => []

def testPush (r : Row) : List Immediate :=
  match r.handler with
  | .push n =>
    [0,n/2,n,n+2].map fun count =>
      let bytes := (List.range count).map (fun i => UInt8.ofNat (i+1))
      let code := 91 :: UInt8.ofNat r.code :: bytes
      ⟨r.code,count,numeric (pushData code 1 n),advance code 1⟩
  | _ => []

def testBitmap (b : Bitmap) : Bool :=
  let bits := fillBitmap b.code b.code.length 0 (fun _ => 0)
  decide ((List.range (b.code.length/8+1+4)).map bits = b.bytes)

def stepTo (code : List UInt8) : Nat → Option State
  | 0 => some {}
  | n+1 => (stepTo code n).bind (fun s => resume code {} s 0)

-- Execute the one or two PUSH instructions that supplied the operands
-- before checking the outcome of the actual JUMP or JUMPI.
def testJump (j : Jump) : Bool :=
  let prior := stepTo j.code j.stack.length
  let next := prior.bind (fun s => resume j.code {} s 0)
  decide (prior = some ⟨j.pc,j.stack⟩ ∧ next.isSome = j.accepted)

end Ghost.VMStack
