import CreateRules

namespace Ghost.VMCreate

open Ghost.VMFlow

variable {c : Context} {q : Request} {r : Reply} {bytes : List UInt8}
  {gas : Nat} {events : List Event}

theorem constants :
    plainOp = 240 ∧ saltedOp = 245 ∧ maximumCode = 24576 ∧
    VMMemory.maxInit = 2 * maximumCode ∧ deposit = 200 ∧
    reserveDivisor = 64 ∧ bannedPrefix = 239 ∧
    maximumCode * deposit < 2^64 := by decide +kernel

theorem codeGate (gas : Nat) (bytes : List UInt8) (events : List Event) :
    let r := settleCode gas bytes events
    (r.reason = .deployed ↔ bytes.length ≤ maximumCode ∧
      bytes.head? ≠ some bannedPrefix ∧ bytes.length*deposit ≤ gas) ∧
    r.data = bytes ∧ r.events = events ∧ r.buffer = [] ∧
    r.reason.entered ∧ r.reason.touched ∧
    (if r.reason = .deployed then r.gas + bytes.length*deposit = gas else r.gas = 0) := by
  simp only [settleCode]
  split
  · simp [Reply.buffer,Exit.entered,Exit.touched,Nat.not_le.mpr ‹_›]
  split
  · simp [Reply.buffer,Exit.entered,Exit.touched,‹_›]
  rename_i small clear
  split <;> simp [Reply.buffer,Exit.entered,Exit.touched,Nat.le_of_not_gt small,clear] <;> omega

theorem oversized (tooLong : maximumCode < bytes.length) :
    settleCode gas bytes events = ⟨.oversized,0,bytes,events⟩ := by
  simp [settleCode,tooLong]

theorem badPrefix (fits : bytes.length ≤ maximumCode) (bad : bytes.head? = some bannedPrefix) :
    settleCode gas bytes events = ⟨.prefix,0,bytes,events⟩ := by
  simp [settleCode,bad,Nat.not_lt.mpr fits]

theorem unpaid (fits : bytes.length ≤ maximumCode) (valid : bytes.head? ≠ some bannedPrefix)
    (short : gas < bytes.length * deposit) :
    settleCode gas bytes events = ⟨.unpaid,0,bytes,events⟩ := by
  simp [settleCode,Nat.not_lt.mpr fits,valid,Nat.not_le.mpr short]

theorem codeDebit (fits : bytes.length ≤ maximumCode) (valid : bytes.head? ≠ some bannedPrefix)
    (paid : bytes.length * deposit ≤ gas) :
    settleCode gas bytes events = ⟨.deployed,gas-bytes.length*deposit,bytes,events⟩ ∧
    bytes.length*deposit < 2^64 := by
  refine ⟨by simp [settleCode,Nat.not_lt.mpr fits,valid,paid],?_⟩
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right deposit fits) (by decide)

theorem initRun (done : runInit q = some r) :
    (q.input = [] ∧ r = ⟨.deployed,q.gas,[],[]⟩) ∨
    (q.input ≠ [] ∧ localCode q.program ∧
      ∃ tr, run q.program (q.gas+1) (start q.program q.gas) = some tr ∧
        Result q.program q.gas (start q.program q.gas) tr ∧ r = settleRun tr) := by
  simp only [runInit,List.isEmpty_iff,Bool.and_eq_true,decide_eq_true_eq] at done
  split at done
  · exact .inl ⟨‹_›,(Option.some.inj done).symm⟩
  split at done
  next ok =>
    obtain ⟨⟨⟨pure,profile⟩,width⟩,small⟩ := ok
    obtain ⟨tr,ran,result⟩ := total width profile q.gas small
    rw [ran,Option.map_some] at done
    exact .inr ⟨‹_›,pure,tr,ran,result,(Option.some.inj done).symm⟩
  · contradiction

theorem initComplete (pure : localCode q.program) (profile : supported q.program)
    (length : q.input.length+32 < 2^63) (width : q.gas < 2^63) :
    ∃ r, runInit q = some r := by
  obtain ⟨tr,done,_⟩ := total length profile q.gas width
  simp [runInit,pure,profile,length,width,done]
  split <;> simp

theorem initEffects (done : runInit q = some r) :
    r.gas ≤ q.gas ∧ r.reason.entered ∧ r.reason.touched ∧
      (r.reason ≠ .deployed → r.reason ≠ .reverted → r.gas = 0) := by
  rcases initRun done with ⟨_,rfl⟩|⟨_,_,tr,_,result,rfl⟩
  · simp [Exit.entered,Exit.touched]
  have small : tr.halt.gas ≤ q.gas := by
    have nonempty := result.nonempty
    have size := result.exactBound
    change tr.events.length + tr.halt.gas ≤ q.gas+1 at size
    omega
  unfold settleRun
  split
  · obtain ⟨_,_,_,_,entered,touched,bill⟩ := codeGate tr.halt.gas tr.halt.output tr.events
    refine ⟨?_,entered,touched,?_⟩
    · split at bill <;> omega
    · intro failed _
      rwa [if_neg failed] at bill
  split <;> simp [Exit.entered,Exit.touched,small]

theorem insufficient (low : c.balance < q.value) :
    host c q = some ⟨.funds,q.gas,[],[]⟩ := by simp [host,low]

theorem exhaustedNonce (enough : q.value ≤ c.balance) (limit : c.nonce+1 ≥ 2^64) :
    host c q = some ⟨.nonce,q.gas,[],[]⟩ := by simp [host,Nat.not_lt.mpr enough,limit]

theorem collision (enough : q.value ≤ c.balance) (room : c.nonce+1 < 2^64) (taken : c.occupied) :
    host c q = some ⟨.collision,0,[],[]⟩ := by simp [host,Nat.not_lt.mpr enough,taken]; omega

theorem hostRun (ok : host c q = some r) :
    r.gas ≤ q.gas ∧
    (r.reason.touched ↔ q.value ≤ c.balance ∧ c.nonce+1 < 2^64) ∧
    (r.reason.entered ↔ r.reason.touched ∧ c.occupied = false) ∧
    (r.reason.entered → runInit q = some r) := by
  unfold host at ok
  split at ok
  · cases ok
    simp [Exit.entered,Exit.touched]
    omega
  split at ok
  · cases ok
    simp [Exit.entered,Exit.touched]
    omega
  split at ok
  next occupied =>
    cases ok
    simp [Exit.entered,Exit.touched,occupied]
    omega
  next clear =>
    obtain ⟨bound,entered,touched,_⟩ := initEffects ok
    simp [bound,entered,touched,ok,clear]
    omega

theorem successEntered (done : host c q = some r) (created : r.reason = .deployed) :
    q.value ≤ c.balance ∧ c.nonce+1 < 2^64 ∧ c.occupied = false ∧ runInit q = some r := by
  obtain ⟨_,touch,enter,ran⟩ := hostRun done
  have yes : r.reason.entered := by rw [created]; rfl
  exact ⟨(touch.mp (enter.mp yes).1).1,(touch.mp (enter.mp yes).1).2,
    (enter.mp yes).2,ran yes⟩

theorem response (c : Context) (r : Reply) :
    (r.reason = .deployed → r.word c = c.address ∧ r.buffer = []) ∧
    (r.reason = .reverted → r.word c = 0 ∧ r.buffer = r.data) ∧
    (r.reason ≠ .deployed → r.reason ≠ .reverted → r.word c = 0 ∧ r.buffer = []) := by
  cases e : r.reason <;> simp [Reply.word,Reply.buffer,e]

end Ghost.VMCreate

#print axioms Ghost.VMCreate.constants
#print axioms Ghost.VMCreate.codeGate
#print axioms Ghost.VMCreate.oversized
#print axioms Ghost.VMCreate.badPrefix
#print axioms Ghost.VMCreate.unpaid
#print axioms Ghost.VMCreate.codeDebit
#print axioms Ghost.VMCreate.initRun
#print axioms Ghost.VMCreate.initComplete
#print axioms Ghost.VMCreate.initEffects
#print axioms Ghost.VMCreate.insufficient
#print axioms Ghost.VMCreate.exhaustedNonce
#print axioms Ghost.VMCreate.collision
#print axioms Ghost.VMCreate.hostRun
#print axioms Ghost.VMCreate.successEntered
#print axioms Ghost.VMCreate.response
