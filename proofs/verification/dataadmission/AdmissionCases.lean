import AdmissionRecovery
import EncodingFixtures

namespace Ghost.DataAdmission
open RevealEncoding
open RevealEncoding.Fixture (pattern word)

structure Row where
  kind : Nat
  id : Nat
  verdict : Verdict
  output : Option (Parameters × Request)
  submitted : Option (Option Fault)
  deriving DecidableEq

def fee (id : Nat) : Amount :=
  match id with
  | 1 => ⟨List.replicate 15 0 ++ [1],by simp⟩
  | 2 => ⟨List.replicate 8 0 ++ [3,120,45,172,233,217,0,0],by simp⟩
  | 3 | 10 | 11 | 18 => ⟨List.replicate 16 0,by simp⟩
  | 4 => ⟨List.replicate 8 0 ++ [3,120,45,172,233,217,0,1],by simp⟩
  | 5 => ⟨List.replicate 16 255,by simp⟩
  | _ => Fixture.amount 3

def terms (kind id : Nat) : Terms :=
  let party := match id with
    | 19 => List.replicate 20 0
    | 20 => List.replicate 20 255
    | _ => pattern 20 29
  ⟨if kind = 1 then .reveal else .revoke,party,fee id⟩

def answer (id : Nat) : Except QuoteFault Amount :=
  match id with
  | 12 | 17 => .error .cover
  | 13 => .error .amount
  | 14 => .error .header
  | 15 => .error .range
  | 16 => .error .window
  | 24 => .ok (Fixture.amount 4)
  | _ => .ok (fee id)

def sample (kind id : Nat) : Snapshot :=
  let holding := kind == 3
  let wrong := if holding then id == 10 else id == 8
  let old := if holding then [11,13].contains id else [7,10,23].contains id
  let spent := if holding then [12,13,14].contains id else [9,10,11].contains id
  let refused := if holding then [9,14,17,19].contains id else [6,10,12,18,23].contains id
  let chain := match id with
    | 21 => List.replicate 8 0
    | 22 => List.replicate 8 255
    | _ => pattern 8 1
  { now := ⟨⟨3,word 9⟩,100,fun _ => none,fun _ _ => answer id⟩
    recordTip := ⟨if wrong then 4 else 3,word (if old then 8 else 9)⟩
    spent, chainId := chain, genesis := word 123, root := word 11
    marker := word 10, fingerprint := word 18, owns := !refused }

def question (id : Nat) : Question :=
  let chain := if id = 2 then [1,2,3,4,5,6,7,7] else pattern 8 1
  let version : UInt8 := if id = 3 ∨ id = 16 then 2 else 1
  let observed := if [7,16,17].contains id then none else some (word (if id = 8 then 90 else 12))
  { valid := ![1,13,15].contains id
    params := ⟨chain,[0,version],word (if id = 4 then 124 else 123)⟩
    root := word (if [5,15,18].contains id then 8 else 11)
    fingerprint := word (if [6,18,19].contains id then 9 else 18)
    markerRoot := word 12
    observedRoot := observed }

def expect (kind id : Nat) : Row :=
  let s := sample kind id
  let t := terms kind id
  if kind = 3 then ⟨kind,id,run (hold s (question id)),none,none⟩ else
  let result := run (release s t)
  if result.reason.isSome then ⟨kind,id,result,none,none⟩ else
  let reply := first ((handoff s s t).checks 3)
  ⟨kind,id,result,some (parameters s,request s t),some reply⟩

def expectedRows :=
  (List.range 25).map (expect 1) ++ (List.range 25).map (expect 2) ++ (List.range 20).map (expect 3)

end Ghost.DataAdmission
