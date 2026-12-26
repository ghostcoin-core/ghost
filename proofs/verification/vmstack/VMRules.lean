-- Generated from the interpreter, stack and instruction source.
import VMValues

namespace Ghost.VMStack

def limit : Nat := 1024

def maximum (r : Row) := limit + r.declared.take - r.declared.give

def blocked (r : Row) (f : Frame) :=
  f.frozen && (r.frozen || (f.constructing && r.constructor))

def nodeGate (r : Row) (f : Frame) (depth : Nat) : Gate :=
  if blocked r f then .forbidden r.code
  else if depth < r.declared.take then .under depth r.declared.take
  else if depth > maximum r then .over depth (maximum r)
  else if f.frozen && r.external && !f.allowed then .forbidden r.code
  else .execute

-- The data slice is bottom first. A supplied word models a new value
-- or the result written through peek. Access bounds are proved before
-- interpreting the defaults on List indexing.
def nodeAccess (stack : Data) (value : Word) : Access → Data
  | .push => stack ++ [value]
  | .pop => stack.take (stack.length - 1)
  | .peek => stack.set (stack.length - 1) value
  | .dup n => stack ++ [stack[stack.length - n]?.getD 0]
  | .swap n =>
    let top := stack.length - 1
    let other := stack.length - n
    (stack.set other (stack[top]?.getD 0)).set top (stack[other]?.getD 0)

def getOp (code : List UInt8) (pc : Nat) :=
  if pc < code.length then code[pc]!.toNat else 0

def pushData (code : List UInt8) (pc size : Nat) : List UInt8 :=
  if size = 0 then []
  else if size = 1 then [code[pc+1]?.getD 0]
  else
    let begin := min code.length (pc+1)
    let stop := min code.length (begin+size)
    let part := (code.drop begin).take (stop-begin)
    part ++ List.replicate (size-part.length) 0

def validDest (code : List UInt8) (isCode : Nat → Bool) (dest : Nat) : Bool :=
  if dest ≥ 2^64 || dest ≥ code.length then false
  else if getOp code dest ≠ 91 then false
  else isCode dest

def branch (code : List UInt8) (isCode : Nat → Bool) (pc dest : Nat) (jump : Bool) : Option Nat :=
  if !jump then some ((pc+1) % 2^64)
  else if !(validDest code isCode dest) then none
  else some (((if dest = 0 then 2^64-1 else dest-1) + 1) % 2^64)

-- The signed byte comparison excludes all high-bit-set opcodes.
def width (op : Nat) : Nat :=
  if op ≥ 128 || op < 96 then 0 else op - 96 + 1

def masks : List Nat := [0,1,3,7,15,31,63,127]

def bitGroup (n offset : Nat) : Nat :=
  let low := (255 * 2^offset) % 256
  if n = 16 then low + 256*255 + 65536*(255-low)
  else if n = 8 then low + 256*(255-low)
  else masks[n]?.getD 0 * 2^offset

def groups (n : Nat) : List Nat :=
  List.replicate (n/16) 16 ++ List.replicate (n%16/8) 8 ++
    (if n%8 = 0 then [] else [n%8])

def marked (target pos : Nat) : List Nat → Bool
  | [] => false
  | n :: ns => decide (pos ≤ target ∧ target < pos+n) || marked target (pos+n) ns

def advance (code : List UInt8) (pc : Nat) := pc+1+width (getOp code pc)

def nodeBitmap (code : List UInt8) (target : Nat) : Nat → Nat → Bool
  | 0,_ => false
  | fuel+1,pc =>
    if pc ≥ code.length then false
    else marked target (pc+1) (groups (width (getOp code pc))) ||
      nodeBitmap code target fuel (advance code pc)

def isInstruction (code : List UInt8) (target : Nat) :=
  !nodeBitmap code target code.length 0


-- Bitmap bytes indexed from zero. Only the first byte is merged. Later
-- bytes, when touched, are assigned directly by setN, set8 and set16.
abbrev Bytes := Nat → Nat

def slotMask (n off j : Nat) : Option Nat :=
  let a := (255 * 2^off) % 256
  let flag := masks[n]?.getD 0 * 2^off
  if j = 0 then some (if 8 ≤ n then a else flag % 256)
  else if j = 1 then
    if n = 16 then some 255
    else if n = 8 then some (255-a)
    else if n = 1 || flag/256 = 0 then none else some (flag/256)
  else if j = 2 && n = 16 then some (255-a)
  else none

def storeChunk (bits : Bytes) (pos n i : Nat) : Nat :=
  if i < pos/8 then bits i else
    match slotMask n (pos%8) (i - pos/8) with
    | none => bits i
    | some value => if i = pos/8 then bits i ||| value else value

def storeGroups (bits : Bytes) (pos : Nat) : List Nat → Bytes
  | [] => bits
  | n :: ns => storeGroups (storeChunk bits pos n) (pos+n) ns

def fillBitmap (code : List UInt8) : Nat → Nat → Bytes → Bytes
  | 0,_,bits => bits
  | fuel+1,pc,bits =>
    if pc ≥ code.length then bits else
      let sizes := groups (width (getOp code pc))
      fillBitmap code fuel (advance code pc) (storeGroups bits (pc+1) sizes)

def codeSegment (bits : Bytes) (pos : Nat) :=
  ((bits (pos/8) >>> (pos%8)) &&& 1) == 0

def packed (code : List UInt8) (target : Nat) :=
  codeSegment (fillBitmap code code.length 0 (fun _ => 0)) target

end Ghost.VMStack
