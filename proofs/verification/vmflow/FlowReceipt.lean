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

end Ghost.VMFlow

#print axioms Ghost.VMFlow.revertResult
#print axioms Ghost.VMFlow.exceptionalResult
#print axioms Ghost.VMFlow.successResult
#print axioms Ghost.VMFlow.settle
#print axioms Ghost.VMFlow.publicRun
