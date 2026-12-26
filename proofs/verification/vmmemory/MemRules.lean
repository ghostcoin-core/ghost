-- Generated from the memory, gas and interpreter source.
import MemTypes

namespace Ghost.VMMemory

def modulus : Nat := 2^64
def cap : Nat := 137438953440
def linear : Nat := 3
def divisor : Nat := 512
def maxInit : Nat := 49152
def logBase : Nat := 375
def logTopic : Nat := 375
def logData : Nat := 8
def coldCost : Nat := 2600 - 100
def transferCost : Nat := 9000
def accountCost : Nat := 25000

def low (n : Nat) := n % modulus
def sub64 (x y : Nat) := low (x + modulus - y)

def safeAdd (x y : Nat) : Option Nat :=
  if (x+y) / modulus ≠ 0 then none else some (low (x+y))

def safeMul (x y : Nat) : Option Nat :=
  if (x*y) / modulus ≠ 0 then none else some (low (x*y))

def end64 (offset size : Nat) : Option Nat :=
  if size ≥ modulus then none
  else if size = 0 then some 0
  else if offset ≥ modulus then none
  else
    let n := low (offset + size)
    if n < offset then none else some n

def measure (a : Args) : Shape → Option Nat
  | .region i j => end64 (a i) (a j)
  | .fixed i n => end64 (a i) n
  | .move i j k => end64 (if a j > a i then a j else a i) (a k)
  | .pair i j k l => do
    let x ← end64 (a i) (a j)
    let y ← end64 (a k) (a l)
    return if x > y then x else y

def wordCount (bytes : Nat) : Nat :=
  if bytes > modulus-1-31 then (modulus-1)/32+1 else (bytes+31)/32

def rounded (a : Args) (s : Shape) : Option Nat :=
  (measure a s).bind fun n => safeMul (wordCount n) 32

def rawTotal (words : Nat) :=
  let square := low (words * words)
  let lin := low (words * linear)
  let quad := square / divisor
  low (lin + quad)

def memoryGas (m : Memory) (bytes : Nat) : Option Quote :=
  if bytes = 0 then some ⟨0,m.cache⟩
  else if bytes > cap then none
  else
    let words := wordCount bytes
    if low (words * 32) > m.bytes then
      let price := rawTotal words
      some ⟨sub64 price m.cache,price⟩
    else some ⟨0,m.cache⟩

def resize (m : Memory) (bytes : Nat) :=
  if m.bytes < bytes then {m with bytes := bytes} else m

def resizeData (xs : List UInt8) (bytes : Nat) :=
  if xs.length < bytes then xs ++ List.replicate (bytes-xs.length) 0 else xs

def useGas (gas cost : Nat) := if gas < cost then none else some (gas-cost)

def isCall : Tariff → Bool
  | .invoke _ _ => true
  | _ => false

def upfront (c : Context) (t : Tariff) : Nat :=
  if isCall t && !c.warm then coldCost else 0

def callExtras (a : Args) (c : Context) (transfers creates : Bool) : Nat :=
  if transfers && a 2 ≠ 0 then
    (if creates && c.empty then accountCost else 0) + transferCost
  else 0

def dynamicBase (a : Args) (c : Context) (fee : Nat) : Tariff → Option Nat
  | .plain => some fee
  | .perWord i rate ext => do
    if a i ≥ modulus then none else
      let words ← safeMul (wordCount (a i)) rate
      let base ← safeAdd fee words
      if ext && !c.warm then safeAdd base coldCost else some base
  | .events i topics => do
    if a i ≥ modulus then none else
      let base ← safeAdd fee logBase
      let base ← safeAdd base (low (topics*logTopic))
      let data ← safeMul (a i) logData
      safeAdd base data
  | .init i rate =>
    if a i ≥ modulus || a i > maxInit then none
    else safeAdd fee (low (rate * ((a i + 31)/32)))
  | .invoke transfers creates => safeAdd (callExtras a c transfers creates) fee

def callGas (available base ask : Nat) : Nat :=
  let left := sub64 available base
  let limit := left - left/64
  if ask ≥ modulus || limit < ask then limit else ask

-- The EIP-2929 call wrapper restores a prepaid cold charge only
-- after the inner calculation returns normally.
def settle (m : Memory) (size available pre base : Nat) (call : Bool) (ask : Nat) : Outcome :=
  let child := if call then callGas available base ask else 0
  match safeAdd base child with
  | none => ⟨.outOfGas,available,m,child⟩
  | some inner =>
    let budget := low (available+pre)
    match safeAdd inner pre with
    | none => ⟨.outOfGas,budget,m,child⟩
    | some cost =>
      match useGas budget cost with
      | none => ⟨.outOfGas,budget,m,child⟩
      | some left =>
        let grown := if size > 0 then resize m size else m
        ⟨.enter,left,grown,child⟩

def charge (op : Op) (a : Args) (c : Context) (m : Memory) (gas : Nat) : Outcome :=
  match useGas gas op.constant with
  | none => reject .outOfGas gas m
  | some budget =>
    match rounded a op.shape with
    | none => reject .overflow budget m
    | some size =>
      let pre := upfront c op.tariff
      match useGas budget pre with
      | none => reject .outOfGas budget m
      | some available =>
        match memoryGas m size with
        | none => reject .outOfGas available m
        | some q =>
          let cached := {m with cache := q.cache}
          match dynamicBase a c q.fee op.tariff with
          | none => reject .outOfGas available cached
          | some base => settle cached size available pre base (isCall op.tariff) (a 0)

end Ghost.VMMemory
