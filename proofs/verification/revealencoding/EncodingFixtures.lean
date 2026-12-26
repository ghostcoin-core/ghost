import EncodingResult

namespace Ghost.RevealEncoding.Fixture

structure Row where
  kind : Nat
  id : Nat
  size : Nat
  fault : Option Fault
  calls : List Call
  exact : Bool
  deriving DecidableEq, Repr

def pattern (length seed : Nat) : Bytes := (List.range length).map fun i => UInt8.ofNat (seed + i)
def word (seed : Nat) := pattern 32 seed

def amount (last : UInt8) : Amount := ⟨List.replicate 13 0 ++ [1,2,last], by simp⟩

def price (id : Nat) (kind : Class) : Except QuoteFault Amount :=
  match id with
  | 13 => .error .amount
  | 14 => .error .header
  | 15 => .error .range
  | 16 | 20 | 21 => .error .window
  | 17 => .error .cover
  | 24 => .ok (amount (if kind == .data then 4 else 3))
  | 37 => .ok (amount 4)
  | _ => .ok (amount 3)

def maximum : Nat := 18446744073709551615

def heights (id : Nat) : Nat × Nat :=
  match id with
  | 28 => (99,100)
  | 29 => (0,1)
  | 33 => (18,100)
  | 34 => (maximum-2,maximum)
  | 35 => (maximum-1,maximum)
  | 36 => (0,2)
  | _ => (98,100)

def common (kind id : Nat) : Common :=
  let chain := pattern 8 1
  { now := {
      tip := ⟨3,word 9⟩
      height := (heights id).2
      roots := fun _ => if id == 30 || id == 32 then none else some (word (if id == 31 then 5 else 11))
      quote := fun k _ => price id k }
    network := if id == 6 || id == 18 then 4 else 3
    recordTip := ⟨3,word (if id == 7 || id == 19 then 8 else 9)⟩
    version := [0, if kind == 0 then 2 else 1]
    chain := chain
    recordChain := if id == 8 then [1,2,3,4,5,6,7,7] else chain
    marker := word 10
    recordMarker := word (if id == 10 || id == 20 then 4 else 10)
    root := word 11
    fee := if id == 11 then [1] ++ List.replicate 15 0 ++ (amount 3).val
           else feeWord (amount (if id == 12 then 4 else 3)) }

def spent (id : Nat) := id == 9 || id == 18 || id == 19

def coin (id : Nat) : Coin :=
  { toCommon := common 0 id
    status := if spent id then .spent else if id == 22 then .empty else if id == 23 then .waiting
              else .settled (word (if (27 ≤ id ∧ id ≤ 31) ∨ (33 ≤ id ∧ id ≤ 36) then 19 else 11))
    commitment := word 2
    recordCommitment := word (if id == 24 then 1 else 2)
    tree := if id == 25 then 8 else 7
    recordTree := 7
    position := if id == 26 then 32 else 31
    recordPosition := 31
    height := (heights id).1
    approved := amount 3
    remainder := word 12
    recipient := pattern 20 13
    out := word 14
    note := pattern 380 15
    tag := pattern 16 16 }

def data (kind id : Nat) : Data :=
  { toCommon := common kind id
    spent := spent id
    recordRoot := word (if id == 23 then 19 else 11)
    cf := word 18
    recordCF := word (if id == 22 then 3 else 18)
    purpose := if kind == 1 then .reveal else .revoke
    party := if id == 25 then List.replicate 12 0 ++ pattern 20 29 else word 17 }

def size (id : Nat) : Nat :=
  match id with
  | 1 => 0
  | 2 => 1
  | 3 => 1638399
  | 4 => 1638400
  | 5 | 20 | 21 => 1638401
  | _ => 43

def expected (kind id : Nat) : Row :=
  let n := size id
  if kind == 0 then
    let x := coin id
    ⟨kind,id,n,first (x.checks n),x.calls n,true⟩
  else
    let x := data kind id
    ⟨kind,id,n,first (x.checks n),x.calls n,true⟩

def expectedRows :=
  (List.range 38).map (expected 0) ++ (List.range 26).map (expected 1) ++ (List.range 26).map (expected 2)

end Ghost.RevealEncoding.Fixture
