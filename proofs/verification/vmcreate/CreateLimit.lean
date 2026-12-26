import CreateTrials

namespace Ghost.VMCreate

open Ghost.VMFlow

-- The large output is represented by a length, with an exact proof that
-- the initialization frame returns that many zero bytes.
structure LimitResult where
  reason : Exit
  left : Nat
  stored : Nat
  nonce : Nat
  creator : Nat
  warm : Bool
  existsAfter : Bool
  deriving DecidableEq, Repr

structure LimitTrial where
  kind : Method
  size : Nat
  gas : Nat
  observed : LimitResult

def LimitTrial.request (t : LimitTrial) : Request :=
  ⟨t.kind,0,t.gas,[97,UInt8.ofNat (t.size/256),UInt8.ofNat t.size,95,243],
    if t.kind = .salted then some 5 else none⟩

def emptyTarget (address : Nat) : Context := ⟨address,7,77,none⟩

def stored (address : Nat) (q : Request) (r : Reply) : LimitResult :=
  let state := changed (emptyTarget address) false ⟨q,r⟩
  let target := state.target.getD {}
  ⟨r.reason,r.gas,target.code.length,target.nonce,state.nonce,state.warm,state.target.isSome⟩

def limitResult (n gas : Nat) : LimitResult :=
  if n > maximumCode then ⟨.oversized,0,0,0,8,true,false⟩
  else if n * deposit ≤ gas then ⟨.deployed,gas-n*deposit,n,1,8,true,true⟩
  else ⟨.unpaid,0,0,0,8,true,false⟩

theorem zeroCode (address : Nat) (q : Request) (n gas : Nat) (events : List Event) :
    stored address q (settleCode gas (List.replicate n 0) events) = limitResult n gas := by
  have valid : (List.replicate n (0 : UInt8)).head? ≠ some bannedPrefix := by
    rw [List.head?_replicate]
    split <;> decide
  simp only [stored,settleCode,List.length_replicate,valid,limitResult,↓reduceIte]
  split
  · rfl
  split
  · simp [changed,deployed,emptyTarget]
  · rfl

def pushes (p : Program) (s : Machine) : Option Machine :=
  match step p s with
  | .halt _ => none
  | .next t =>
    match step p t with
    | .halt _ => none
    | .next u => some u

def returned (s : Machine) :=
  VMMemory.charge (memoryOp .ret) (VMMemory.back s.vm.stack) (accessContext s) s.mem s.gas

def limitCheck (t : LimitTrial) :=
  let q := t.request
  let p := q.program
  localCode p && supported p && decide (3 ≤ q.gas+1) && decide (q.gas < 2^63) &&
  match pushes p (start p q.gas) with
  | none => false
  | some s =>
    decide (opcode p s = 243) &&
    decide (VMStack.nodeGate (row (opcode p s)) {} s.vm.stack.length = .execute) &&
    decide (s.bytes = [] ∧ s.mem = {} ∧ s.gas < VMMemory.modulus) &&
    decide (VMMemory.back s.vm.stack 0 = 0 ∧ VMMemory.back s.vm.stack 1 = t.size) &&
    decide ((returned s).status = .enter) &&
    decide (limitResult t.size (returned s).gas = t.observed)

theorem zeroRegion {s : Machine} {n : Nat} (blank : s.bytes = [] ∧ s.mem = {} ∧ s.gas < VMMemory.modulus)
    (args : VMMemory.back s.vm.stack 0 = 0 ∧ VMMemory.back s.vm.stack 1 = n)
    (paid : (returned s).status = .enter) :
    let data := VMMemory.resizeData s.bytes (returned s).mem.bytes
    VMCalls.readIn data (VMMemory.low (VMMemory.back s.vm.stack 0))
      (VMMemory.low (VMMemory.back s.vm.stack 1)) = List.replicate n 0 := by
  obtain ⟨empty,initial,width⟩ := blank
  obtain ⟨_,_,backed,_⟩ := expansion (op:=.ret) (s:=s) (c:=accessContext s)
    (by rw [initial]; exact VMMemory.newReady) width (by rw [initial,empty]; rfl) paid
  obtain ⟨span,len⟩ := sliceResult backed rfl
  have zeros : VMMemory.resizeData s.bytes (returned s).mem.bytes =
      List.replicate (returned s).mem.bytes 0 := by
    rw [empty,(VMMemory.resizedData [] _).1]
    simp
  change VMCalls.readIn (VMMemory.resizeData s.bytes (returned s).mem.bytes) _ _ = _
  unfold returned
  rw [span,args.1,args.2,List.drop_zero]
  exact (show ∀ l : List UInt8, l = List.replicate (returned s).mem.bytes 0 →
      (l.take n).length = n → l.take n = List.replicate n 0 by
    intro l allZero long
    rw [allZero,List.take_replicate]
    rw [allZero,List.take_replicate,List.length_replicate] at long
    rw [long]) _ zeros (by rwa [span,args.1,args.2,List.drop_zero] at len)

theorem pushesExact {p : Program} {start last : Machine}
    (ran : pushes p start = some last) :
    ∃ mid, step p start = .next mid ∧ step p mid = .next last := by
  unfold pushes at ran
  split at ran
  · contradiction
  next mid one =>
    split at ran
    · contradiction
    next _ two => cases ran; exact ⟨mid,one,two⟩

theorem limitRun {t : LimitTrial} (checked : limitCheck t) (address : Nat) :
    ∃ r, host (emptyTarget address) t.request = some r ∧
      r.data = List.replicate t.size 0 ∧ stored address t.request r = t.observed := by
  simp only [limitCheck,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨localProgram,covered⟩,fuel⟩,small⟩,done⟩ := checked
  split at done
  · contradiction
  next s pushed =>
    obtain ⟨u,one,two⟩ := pushesExact pushed
    simp only [Bool.and_eq_true,decide_eq_true_eq] at done
    obtain ⟨⟨⟨⟨⟨op,gate⟩,blank⟩,args⟩,paid⟩,expected⟩ := done
    let p := t.request.program
    let gas := t.request.gas
    let tr : Trace := ⟨[event p (start p gas),event p u,event p s],
      ⟨.returned,(returned s).gas,s.world,List.replicate t.size 0⟩⟩
    have last : step p s = .halt tr.halt := by
      change opcode p s = 243 at op
      change VMStack.nodeGate (row (opcode p s)) {} s.vm.stack.length = .execute at gate
      have decodeOp : decode (opcode p s) = .sized .ret := by rw [op]; decide
      have output := zeroRegion blank args paid
      unfold returned at output paid
      simp only [step,← show opcode p s = VMStack.getOp p.code s.vm.pc from rfl,gate,decodeOp,
        VMFlow.execute,memory,paid,terminal,output,endFrame,tr]
      rfl
    have short : run p 3 (start p gas) = some tr := by
      change step p (start p gas) = .next u at one
      change step p u = .next s at two
      rw [run,one]
      simp only [run,two,last,Option.map_some]
      rfl
    have long := complete (sound short).1 (Nat.le_trans (sound short).2 fuel)
    have init : runInit t.request = some (settleRun tr) := by
      have fixed : t.request.input.length+32 < 2^63 := by change 5+32 < 2^63; decide
      have nonempty : t.request.input.isEmpty = false := rfl
      unfold p gas at long
      simp [runInit,nonempty,localProgram,covered,small,fixed,long]
    refine ⟨_,show host (emptyTarget address) t.request = some (settleRun tr) from init,?_,?_⟩
    · exact (codeGate (returned s).gas (List.replicate t.size 0) tr.events).2.1
    · exact (zeroCode address t.request t.size (returned s).gas tr.events).trans expected

end Ghost.VMCreate

#print axioms Ghost.VMCreate.zeroCode
#print axioms Ghost.VMCreate.zeroRegion
#print axioms Ghost.VMCreate.pushesExact
#print axioms Ghost.VMCreate.limitRun
