-- Generated from the four ordinary CALL handlers, frame checks,
-- journal placement, stipend and returned-gas branches.
import CallTypes

namespace Ghost.VMCalls

open Ghost.VMMemory (Args Memory Outcome low)

def enterMode (prior request : Bool) := if request && !prior then true else prior

def exitMode (prior request : Bool) := if request && !prior then false else enterMode prior request

def callDepth : Nat := 1024
def stipend : Nat := 2300
def keepRevertGas := true
def writeRevert := true

def opcode : Kind → Nat
  | .call => 241
  | .callCode => 242
  | .delegate => 244
  | .static => 250

def takesValue : Kind → Bool
  | .call | .callCode => true
  | .delegate | .static => false

def inputAt (k : Kind) := if takesValue k then 3 else 2
def outputAt (k : Kind) := if takesValue k then 5 else 4
def arity (k : Kind) := if takesValue k then 7 else 6
def amount (k : Kind) (a : Args) := if takesValue k then a 2 else 0
def address (a : Args) := a 1 % 2^160

def bonus (k : Kind) (a : Args) := if amount k a ≠ 0 then stipend else 0

def callee (k : Kind) (p : Parent) (t : Target) (a : Args) : Parent :=
  let dest := address a
  let next := p.depth+1
  match k with
  | .call => ⟨next,dest,p.self,a 2,p.readOnly,t.policy⟩
  | .callCode => ⟨next,p.self,p.self,a 2,p.readOnly,p.frozen⟩
  | .delegate => ⟨next,p.self,p.caller,p.value,p.readOnly,p.frozen⟩
  | .static => ⟨next,dest,p.self,0,true,t.code && t.policy⟩

-- Handler checks happen after the interpreter's gas debit.
def guardCall (k : Kind) (p : Parent) (t : Target) (a : Args) : Option Fatal :=
  if (k = .call || k = .static) && p.frozen && !t.permitted then some .frozenTarget
  else if k = .call && p.readOnly && a 2 ≠ 0 then some .writeProtection
  else none

def dispatch (k : Kind) (p : Parent) (t : Target) (a : Args) : Path :=
  match guardCall k p t a with
  | some err => .stop err
  | none =>
    if p.depth > callDepth then .refused .depth
    else if k = .call && a 2 ≠ 0 && t.policy then .refused .policy
    else if (k = .callCode || (k = .call && a 2 ≠ 0)) && !t.canPay then .refused .funds
    else if k = .call && !t.present && a 2 = 0 then .missing
    else if k = .call && !t.code then .noCode
    else .entered (callee k p t a)

def childResult (x : Child) : Returned :=
  let credit := if x.result ≠ .success && !(keepRevertGas && x.result = .revert) then 0 else x.left
  ⟨some x.result,credit,x.data⟩

def settleChild (grant : Nat) (x : Child) : Path → Option Returned
  | .stop _ => none
  | .refused _ => some ⟨none,grant,[]⟩
  | .missing | .noCode => some ⟨some .success,grant,[]⟩
  | .entered _ => some (childResult x)

def copyOut (mem data : List UInt8) (offset size : Nat) : List UInt8 :=
  if size > 0 then
    let n := min data.length size
    mem.take offset ++ data.take n ++ mem.drop (offset+n)
  else mem

def readIn (mem : List UInt8) (offset size : Nat) : List UInt8 :=
  if size = 0 then []
  else if mem.length > offset then (mem.drop offset).take size else []

def inputs (k : Kind) (a : Args) (mem : List UInt8) :=
  readIn mem (low (a (inputAt k))) (low (a (inputAt k + 1)))

def finish (k : Kind) (a : Args) (debit : Outcome) (mem : List UInt8) (r : Returned) : Resume :=
  let flag := if r.result = some .success then 1 else 0
  let data := if r.result = some .success || (writeRevert && r.result = some .revert) then
    copyOut mem r.data (low (a (outputAt k))) (low (a (outputAt k+1))) else mem
  ⟨low (debit.gas + r.credit),flag,data,r.data⟩

def effect : Kind → VMMemory.Op
  | .call => ⟨241,100,.pair 5 6 3 4,.invoke true true⟩
  | .callCode => ⟨242,100,.pair 5 6 3 4,.invoke true false⟩
  | .delegate => ⟨244,100,.pair 4 5 2 3,.invoke false false⟩
  | .static => ⟨250,100,.pair 4 5 2 3,.invoke false false⟩

def debit (s : Site) :=
  VMMemory.charge (effect s.kind) s.args s.env s.mem s.gas

def grant (s : Site) := low ((debit s).child + bonus s.kind s.args)

def parentResult (s : Site) (mem : List UInt8) (path : Path) (x : Child) : Option Resume :=
  (settleChild (grant s) x path).map (finish s.kind s.args (debit s) mem)

def snapshots : Path → Bool
  | .stop _ | .refused _ => false
  | _ => true

def rollback (x : Child) : Path → Bool
  | .entered _ => decide (x.result ≠ .success)
  | _ => false

end Ghost.VMCalls
