import FlowMeter

namespace Ghost.VMFlow

open Ghost.GasFees (Offer Usage Eligible buy prepay price charged remaining refund reward burned net
  gross gasUsed returnValue returnGas)

def finalSlot (p : Program) (h : Halt) (key : Nat) :=
  if h.why.success then readSlot p h.world.slots key else lookup key p.initial

def transfer (p : Program) (h : Halt) := if h.why.success then p.value else 0

structure Receipt (o : Offer) (before : Nat) (h : Halt) where
  status : Bool
  gas : Nat
  cumulative : Nat
  output : List UInt8
  deriving DecidableEq, Repr

def receipt (o : Offer) (before : Nat) (h : Halt) : Receipt o before h :=
  let cost := charged o (usage h)
  ⟨h.why.success, cost, before + cost, if h.why.exceptional then [] else h.output⟩

variable {p : Program} {h : Halt} {o : Offer} {gas before pool limit balance intrinsic : Nat}
  {tr : Trace} {qs : List Nat}

theorem revertResult (why : h.why = .reverted) (p : Program) (o : Offer) (before : Nat) :
    receipt o before h = ⟨false,o.limit-h.gas,before+(o.limit-h.gas),h.output⟩ ∧
    usage h = ⟨h.gas,0⟩ ∧ transfer p h = 0 ∧
    (∀ k, finalSlot p h k = lookup k p.initial) := by
  simp only [receipt,usage,transfer,finalSlot,why]
  simp [Reason.exceptional,Reason.success,(GasFees.noCounter o h.gas).2.1]

theorem exceptionalResult (why : h.why.exceptional) (p : Program) (o : Offer) (before : Nat) :
    receipt o before h = ⟨false,o.limit,before+o.limit,[]⟩ ∧
    usage h = ⟨0,0⟩ ∧ transfer p h = 0 ∧
    (∀ k, finalSlot p h k = lookup k p.initial) := by
  have failed : h.why.success = false := by
    simp [Reason.exceptional] at why
    exact why.1
  simp [receipt,usage,transfer,finalSlot,why,failed,(GasFees.exhausted o).1]

theorem successResult (done : h.why.success) (p : Program) (o : Offer) (before : Nat) :
    (receipt o before h).status ∧ (receipt o before h).output = h.output ∧
    usage h = ⟨h.gas,h.world.counter⟩ ∧ transfer p h = p.value ∧
    (∀ k, finalSlot p h k = readSlot p h.world.slots k) := by
  simp [receipt,usage,transfer,finalSlot,Reason.exceptional,done]

structure Settled (p : Program) (o : Offer) (gas intrinsic before pool balance limit : Nat)
    (tr : Trace) (qs : List Nat) : Prop where
  tariffList : Charges p (start p gas) tr qs
  count : qs.length = tr.events.length
  frame : qs.sum + (usage tr.halt).left = gas
  cap : refund o (usage tr.halt) = min (usage tr.halt).counter ((intrinsic + qs.sum)/5)
  gasUsed : (receipt o before tr.halt).gas + refund o (usage tr.halt) = intrinsic + qs.sum
  fee : prepay o = returnValue o (usage tr.halt) + reward o (usage tr.halt) + burned o (usage tr.halt)
  width : (receipt o before tr.halt).cumulative < 2^64
  block : (receipt o before tr.halt).cumulative +
    returnGas o (usage tr.halt) (buy o balance pool).pool = limit
  funds : net o (usage tr.halt) + transfer p tr.halt ≤ balance

theorem settle (width : p.code.length+32 < 2^63) (profile : supported p)
    (small : gas < 2^63) (ok : Eligible o balance pool) (value : o.value = p.value)
    (budget : intrinsic + gas = o.limit) (block : before + pool = limit) (bounded : limit < 2^64)
    (path : Executes p (start p gas) tr) :
    ∃ qs, Settled p o gas intrinsic before pool balance limit tr qs := by
  obtain ⟨qs,trace⟩ := charges path
  obtain ⟨count,total⟩ := telescope width ((supportExact p).mp profile) (beginFrame p gas small) trace
  change qs.sum + (usage tr.halt).left = gas at total
  have valid : (usage tr.halt).left ≤ o.limit := by omega
  have amount : gross o (usage tr.halt) = intrinsic + qs.sum := by unfold gross gasUsed; omega
  have cap := GasFees.refundExact o (usage tr.halt)
  have units := (GasFees.gasIdentity valid).2.2.2.1
  rw [amount] at cap units
  have budgeted := GasFees.receiptBudget ok valid block bounded
  refine ⟨qs,trace,count,total,cap,units,GasFees.refundAndFee ok.baseBound valid,
    budgeted.1,budgeted.2,?_⟩
  have paid := (GasFees.monetaryWords ok valid).2.2.2.2
  unfold transfer
  split <;> omega

theorem publicRun (width : p.code.length+32 < 2^63) (profile : supported p)
    (small : gas < 2^63) (ok : Eligible o balance pool) (value : o.value = p.value)
    (budget : intrinsic + gas = o.limit) (block : before + pool = limit) (bounded : limit < 2^64) :
    ∃ tr qs, run p (gas+1) (start p gas) = some tr ∧ Result p gas (start p gas) tr ∧
      Settled p o gas intrinsic before pool balance limit tr qs ∧
      (∀ other, Executes p (start p gas) other → other = tr) := by
  obtain ⟨tr,done,result⟩ := total width profile gas small
  have path := (sound done).1
  obtain ⟨qs,settled⟩ := settle width profile small ok value budget block bounded path
  exact ⟨tr,qs,done,result,settled,fun _ alt => unique alt path⟩

-- AddLog records transaction and global order, GetLogs supplies block metadata.
-- A payload reference is the zero-based emission position inside this frame.
def retained (h : Halt) := if h.why.success then h.world.logs else []

def published (p : Program) (index : Nat) (payload : Payload) : Log :=
  ⟨p.context.address,payload,p.context.number,p.context.transaction,
    p.context.txIndex,p.context.blockHash,index⟩

def receiptLogs (p : Program) (h : Halt) : List Log :=
  ((retained h).zipIdx p.context.firstLog).map fun r => published p r.2 r.1

def logRefs (p : Program) (n : Nat) : List (Nat × Nat) :=
  (List.range n).map fun i => (p.context.firstLog+i,i)

def resolve (p : Program) (h : Halt) (ref : Nat × Nat) : Option Log :=
  h.world.logs[ref.2]?.map (published p ref.1)

theorem logIndex (p : Program) (h : Halt) (i : Nat) :
    (receiptLogs p h)[i]? =
    (retained h)[i]?.map (published p (p.context.firstLog+i)) := by
  simp only [receiptLogs,List.getElem?_map,List.getElem?_zipIdx,Option.map_map]
  rfl

theorem publishedPayloads (p : Program) (h : Halt) :
    (receiptLogs p h).map Log.payload = retained h ∧
    (receiptLogs p h).length = (retained h).length := by
  refine ⟨?_,by simp [receiptLogs]⟩
  rw [receiptLogs,List.map_map]
  exact List.zipIdx_map_fst _ _

theorem logDiscarded (failed : h.why.success = false) (p : Program) :
    receiptLogs p h = [] := by simp [receiptLogs,retained,failed]

theorem returnBoundsResult (bad : h.why = .returnBounds) (p : Program)
    (o : Offer) (before : Nat) :
    receiptLogs p h = [] ∧ receipt o before h = ⟨false,o.limit,before+o.limit,[]⟩ ∧
    usage h = ⟨0,0⟩ ∧ transfer p h = 0 ∧
    (∀ k, finalSlot p h k = lookup k p.initial) := by
  exact ⟨logDiscarded (by rw [bad]; rfl) p,exceptionalResult (by rw [bad]; rfl) p o before⟩

theorem resolveLogs (p : Program) (h : Halt) :
    (logRefs p (retained h).length).map (resolve p h) = (receiptLogs p h).map some := by
  cases done : h.why.success with
  | false => simp [logRefs,logDiscarded done,retained,done]
  | true =>
    apply List.ext_getElem (by simp [logRefs,receiptLogs])
    intro i hi hj
    have inside : i < h.world.logs.length := by simpa [logRefs,retained,done] using hi
    simp [logRefs,resolve,retained,receiptLogs,done,inside,List.getElem_zipIdx]

-- A lower bound on total gross charges for successful receipts. Include
-- every topic and emitted byte. Expansion and non-log work only add gas.
def Payload.fee (l : Payload) := 375 + 375*l.topics.length + 8*l.data.length

def logGas (logs : List Payload) := (logs.map Payload.fee).sum

theorem logBase (logs : List Payload) : 375 * logs.length ≤ logGas logs := by
  induction logs with
  | nil => exact Nat.le_refl 0
  | cons head tail ih =>
    change 375 * (tail.length+1) ≤ head.fee + logGas tail
    unfold Payload.fee
    omega

theorem emissionFee {op : Mem} {n : Nat} {args : VMMemory.Args} {data : List UInt8}
    (kind : op.topics = some n) (backed : Backed op args data) (w : World)
    (c : VMMemory.Context) (m : VMMemory.Memory) :
    logGas (emit op args data w).logs + VMMemory.delta m (VMMemory.need args (.region 0 1)) =
    logGas w.logs + VMMemory.required (memoryOp op) args c m := by
  obtain ⟨count,_,_,width⟩ := payloadExact kind backed
  simp only [emit,kind,logGas,List.map_append,List.map_cons,List.map_nil,List.sum_append_nat,
    List.sum_cons,List.sum_nil,Nat.add_zero,Payload.fee,count,width,logCost kind,Nat.add_assoc]

def LogBudget (amount : Nat) : Step → Prop
  | .next t => logGas t.world.logs ≤ amount
  | .halt stop => stop.why.success → logGas stop.world.logs ≤ amount

variable {s : Machine} {budget : Nat}

theorem logAdvance (p : Program) (s : Machine) (n value : Nat) (paid : logGas s.world.logs ≤ n) :
    LogBudget n (advance p s value) := by
  unfold advance
  split
  · exact paid
  · exact fun h => by contradiction

theorem logMemory (ok : Valid p budget s) (op : Mem) :
    LogBudget (logGas s.world.logs + tariff p s (.sized op)) (memory p s op) := by
  simp only [memory]
  split
  · exact fun h => by contradiction
  · exact fun h => by contradiction
  next enter =>
    obtain ⟨_,_,backed,_⟩ := expansion (op := op) ok.aligned ok.gasBound.2 ok.backing enter
    split
    · exact fun _ => Nat.le_add_right _ _
    · split
      · exact fun h => by contradiction
      · apply logAdvance
        cases kind : op.topics with
        | none => simp [afterMemory,emit,kind]
        | some n =>
          have fee := emissionFee kind backed s.world (accessContext s) s.mem
          exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq fee)

theorem logPrice (ok : Valid p budget s) (i : Instruction) :
    LogBudget (logGas s.world.logs + tariff p s i) (execute p s i) := by
  cases i with
  | outside | invalid => exact fun h => by contradiction
  | stop => exact fun _ => Nat.le_add_right _ _
  | sized op => exact logMemory ok op
  | plain op _ =>
    simp only [execute,ordinary]
    split
    · exact fun h => by contradiction
    · split
      · exact fun _ => Nat.le_add_right _ _
      · apply logAdvance
        simp only [flatWorld]
        split <;> exact Nat.le_add_right _ _
  | exponent =>
    simp only [execute,exponentiate]
    split
    · exact fun h => by contradiction
    · apply logAdvance
      exact Nat.le_add_right _ _
  | invoke k =>
    simp only [execute,invoke]
    split
    · exact fun h => by contradiction
    · exact fun h => by contradiction
    · apply logAdvance
      exact Nat.le_add_right _ _
  | release =>
    simp only [execute,releaseFunds]
    split
    · exact fun h => by contradiction
    split
    · exact fun h => by contradiction
    split <;> exact fun _ => Nat.le_add_right _ _
  | inspect q =>
    simp only [execute,inspectAccount]
    split
    · exact fun h => by contradiction
    · apply logAdvance
      exact Nat.le_add_right _ _
  | load =>
    simp only [execute,loadSlot]
    split
    · exact fun h => by contradiction
    · apply logAdvance
      exact Nat.le_add_right _ _
  | store =>
    simp only [execute,storeSlot]
    split
    · exact fun h => by contradiction
    split
    · exact fun h => by contradiction
    split
    · exact fun h => by contradiction
    · apply logAdvance
      exact Nat.le_add_right _ _

theorem logStep (ok : Valid p budget s) :
    LogBudget (logGas s.world.logs + price p s) (step p s) := by
  simp only [step]
  split
  · exact fun h => by contradiction
  · exact fun h => by contradiction
  · exact fun h => by contradiction
  · exact logPrice ok _

theorem logCharges (width : p.code.length+32 < 2^63) (profile : Covered p)
    (ok : Valid p budget s) (trace : Charges p s tr qs) (done : tr.halt.why.success) :
    logGas tr.halt.world.logs ≤ logGas s.world.logs + qs.sum := by
  induction trace with
  | @halt s h last =>
    have bound := logStep ok
    rw [last] at bound
    change h.why.success at done
    simpa [endCost,Reason.exceptional,done] using
      (show logGas h.world.logs ≤ logGas s.world.logs + price p s from bound done)
  | @next s t tr tail move _ ih =>
    have bound := logStep ok
    have proper := stepExact width profile ok
    rw [move] at bound proper
    rw [List.sum_cons,← Nat.add_assoc]
    exact Nat.le_trans (ih proper.1 done) (Nat.add_le_add_right bound _)

theorem receiptBudget (width : p.code.length+32 < 2^63) (profile : supported p)
    (small : gas < 2^63) (earlier : p.context.firstLog < 2^63)
    (budgeted : Settled p o gas intrinsic before pool balance limit tr qs) :
    let logs := receiptLogs p tr.halt
    375 * logs.length ≤ logGas (logs.map Log.payload) ∧
    logGas (logs.map Log.payload) ≤ qs.sum ∧
    p.context.firstLog + logs.length < 2^64 := by
  have spent : logGas (retained tr.halt) ≤ qs.sum := by
    cases done : tr.halt.why.success with
    | false => simp [retained,done,logGas]
    | true =>
      have fee := logCharges width ((supportExact p).mp profile) (beginFrame p gas small)
        budgeted.tariffList done
      rw [retained,if_pos done]
      simpa [start,logGas] using fee
  obtain ⟨payloads,count⟩ := publishedPayloads p tr.halt
  simp only [payloads,count]
  have base := logBase (retained tr.halt)
  have charged := budgeted.frame
  exact ⟨base,spent,by omega⟩

-- The stop token is successful. Cancellation arriving at an admitted,
-- funded jump retains the preceding effects and pays the jump tariff.
theorem interruptedEffects {s : Machine} (gate : admitted p s) (branch : isJump (opcode p s))
    (signal : flagged p.cancelAt s.gas) (funded : jumpPrice (opcode p s) ≤ s.gas)
    (o : Offer) (before : Nat) :
    let h := Halt.mk .stop (s.gas-jumpPrice (opcode p s)) s.world []
    step p s = .halt h ∧ (receipt o before h).status ∧
    (receipt o before h).output = [] ∧ usage h = ⟨s.gas-jumpPrice (opcode p s),s.world.counter⟩ ∧
    transfer p h = p.value ∧ (∀ k, finalSlot p h k = readSlot p s.world.slots k) ∧
    (receiptLogs p h).map Log.payload = s.world.logs := by
  let h := Halt.mk .stop (s.gas-jumpPrice (opcode p s)) s.world []
  obtain ⟨success,bytes,gas,value,slots⟩ := successResult (h := h) rfl p o before
  rw [interruptedJump gate branch signal,if_neg (Nat.not_lt.mpr funded)]
  exact ⟨rfl,success,bytes,gas,value,slots,(publishedPayloads p h).1⟩

theorem policyDenial (found : opcode p s = 255) (has : 0 < s.vm.stack.length)
    (depth : s.vm.stack.length ≤ 1024) (funded : releasePrice p s ≤ s.gas)
    (flag : owner s ∈ p.policies) (nonzero : p.context.balance+p.value ≠ 0)
    (o : Offer) (before : Nat) :
    let h := Halt.mk .policy (s.gas-releasePrice p s) (mark s.world (owner s)) []
    step p s = .halt h ∧ receipt o before h = ⟨false,o.limit,before+o.limit,[]⟩ ∧
    usage h = ⟨0,0⟩ ∧ transfer p h = 0 ∧ (∀ k, finalSlot p h k = lookup k p.initial) ∧
    receiptLogs p h = [] := by
  let h := Halt.mk .policy (s.gas-releasePrice p s) (mark s.world (owner s)) []
  obtain ⟨result,spent,lost,restored⟩ := exceptionalResult (h := h) rfl p o before
  refine ⟨?_,result,spent,lost,restored,logDiscarded (h := h) rfl p⟩
  rw [releaseExact found has depth funded,if_pos (show blockedRelease p (owner s) by
    exact decide_eq_true ⟨nonzero,flag⟩)]
  rfl

end Ghost.VMFlow

#print axioms Ghost.VMFlow.revertResult
#print axioms Ghost.VMFlow.exceptionalResult
#print axioms Ghost.VMFlow.successResult
#print axioms Ghost.VMFlow.settle
#print axioms Ghost.VMFlow.publicRun
#print axioms Ghost.VMFlow.logIndex
#print axioms Ghost.VMFlow.publishedPayloads
#print axioms Ghost.VMFlow.logDiscarded
#print axioms Ghost.VMFlow.returnBoundsResult
#print axioms Ghost.VMFlow.resolveLogs
#print axioms Ghost.VMFlow.logBase
#print axioms Ghost.VMFlow.emissionFee
#print axioms Ghost.VMFlow.logAdvance
#print axioms Ghost.VMFlow.logMemory
#print axioms Ghost.VMFlow.logPrice
#print axioms Ghost.VMFlow.logStep
#print axioms Ghost.VMFlow.logCharges
#print axioms Ghost.VMFlow.receiptBudget
#print axioms Ghost.VMFlow.interruptedEffects
#print axioms Ghost.VMFlow.policyDenial
