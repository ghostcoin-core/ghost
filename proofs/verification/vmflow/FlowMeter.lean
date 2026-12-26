import FlowRun

namespace Ghost.VMFlow

open Ghost.VMMemory (back required useGas)

-- Independent price before exceptional gas forfeiture. Memory-priced
-- instructions do not forward gas to a child in this profile.
def tariff (p : Program) (s : Machine) : Instruction → Nat
  | .plain _ cost => cost
  | .invoke k => callPrice p s k
  | .release => releasePrice p s
  | .exponent => expPrice (back s.vm.stack 1)
  | .inspect _ => addressPrice s.world (owner s)
  | .sized op => required (memoryOp op) (back s.vm.stack) (accessContext s) s.mem
  | .load => if back s.vm.stack 0 ∈ s.world.warm then VMCalls.warmRead else VMCalls.coldLoad
  | .store =>
    let key := back s.vm.stack 0
    let cell := (focus p key s.world.slots).cell
    (cell.quote (back s.vm.stack 1) (decide (key ∈ s.world.warm))).cost
  | _ => 0

def price (p : Program) (s : Machine) := tariff p s (decode (opcode p s))

def Reason.exceptional (r : Reason) := !(r.success || r == .reverted)

def Debit (before cost : Nat) : Step → Prop
  | .next t => t.gas + cost = before
  | .halt h => h.why.exceptional = false → h.gas + cost = before

variable {p : Program} {s : Machine} {budget fee before : Nat}

theorem paidAdvance (p : Program) (s : Machine) (paid : s.gas + fee = before) (value : Nat) :
    Debit before fee (advance p s value) := by
  unfold advance
  split
  · exact paid
  · exact fun h => by contradiction

theorem payment {left : Nat} (paid : useGas before fee = some left) : left + fee = before := by
  obtain ⟨le,rfl⟩ := VMMemory.paid.mp paid
  exact Nat.sub_add_cancel le

theorem paidStore (p : Program) (s : Machine) :
    Debit s.gas (tariff p s .store) (storeSlot p s) := by
  simp only [storeSlot,VMCalls.checkStore,tariff]
  split
  · exact fun h => by contradiction
  next charge quoted =>
    split at quoted
    · contradiction
    simp only [Option.some.injEq] at quoted
    subst charge
    split
    · exact fun h => by contradiction
    split
    · exact fun h => by contradiction
    next left used => exact paidAdvance p _ (payment used) _

theorem noChild (op : Mem) (a : VMMemory.Args) (c : VMMemory.Context) (m : VMMemory.Memory) (gas : Nat) :
    (VMMemory.success (memoryOp op) a c m gas).child = 0 := by
  cases op <;> rfl

theorem paidMemory (ok : Valid p budget s) (op : Mem) :
    Debit s.gas (tariff p s (.sized op)) (memory p s op) := by
  simp only [memory,tariff]
  split
  · exact fun h => by contradiction
  · exact fun h => by contradiction
  next enter =>
    have proof := VMMemory.correct (dynamicCost op).1 ok.aligned ok.gasBound.2 (back s.vm.stack) (accessContext s)
    have fee := VMMemory.debit (proof.funded.mp enter)
    simp only [noChild,Nat.add_zero,Nat.add_assoc] at fee
    rw [← proof.exact enter] at fee
    split
    · exact fun _ => fee
    · split
      · exact fun h => by contradiction
      · exact paidAdvance p _ fee _

theorem paidHandler (ok : Valid p budget s) (i : Instruction) :
    Debit s.gas (tariff p s i) (execute p s i) := by
  cases i with
  | outside | invalid => exact fun h => by contradiction
  | stop => exact fun _ => rfl
  | store => exact paidStore p s
  | sized op => exact paidMemory ok op
  | exponent =>
    simp only [execute,exponentiate,tariff]
    split
    · exact fun h => by contradiction
    next left used => exact paidAdvance p _ (payment used) _
  | invoke k =>
    simp only [execute,invoke,tariff]
    split
    · exact fun h => by contradiction
    · exact fun h => by contradiction
    next paid =>
      have spent := (callReady (p := p) (k := k) ok.aligned ok.gasBound.2 ok.backing paid).2.2.1
      exact paidAdvance p (resumedFrame p s (callSite p s k)) spent _
  | release =>
    simp only [execute,releaseFunds,tariff]
    split
    · exact fun h => by contradiction
    split
    · exact fun h => by contradiction
    next left used =>
      split <;> exact fun _ => payment used
  | inspect q =>
    simp only [execute,inspectAccount,tariff]
    split
    · exact fun h => by contradiction
    next left used => exact paidAdvance p _ (payment used) _
  | plain op cost =>
    simp only [execute,ordinary,tariff]
    split
    · exact fun h => by contradiction
    next left used =>
      split
      · exact fun _ => payment used
      · exact paidAdvance p _ (payment used) _
  | load =>
    simp only [execute,loadSlot]
    split
    · exact fun h => by contradiction
    next left used => exact paidAdvance p _ (payment used) _

theorem paidStep (ok : Valid p budget s) : Debit s.gas (price p s) (step p s) := by
  simp only [step]
  split
  · exact fun h => by contradiction
  · exact fun h => by contradiction
  · exact fun h => by contradiction
  · exact paidHandler ok _

-- EVM.Call consumes all gas on exceptional failure and restores the
-- pre-call refund counter on every error. A public frame starts at zero.
def usage (h : Halt) : GasFees.Usage :=
  ⟨if h.why.exceptional then 0 else h.gas, if h.why.success then h.world.counter else 0⟩

def endCost (p : Program) (s : Machine) (h : Halt) :=
  if h.why.exceptional then s.gas else price p s

-- The final charge includes forfeiture on an exceptional exit. Every
-- earlier charge uses only the decoded tariff and the pre-step state.
inductive Charges (p : Program) : Machine → Trace → List Nat → Prop
  | halt {s : Machine} {h : Halt} (endStep : step p s = .halt h) :
      Charges p s ⟨[event p s],h⟩ [endCost p s h]
  | next {s t : Machine} {tr : Trace} {tail : List Nat} (move : step p s = .next t)
      (rest : Charges p t tr tail) :
      Charges p s {tr with events := event p s :: tr.events} (price p s :: tail)

variable {tr : Trace} {qs : List Nat}

theorem charges (path : Executes p s tr) : ∃ amounts, Charges p s tr amounts := by
  induction path with
  | halt endStep => exact ⟨_,.halt endStep⟩
  | next move _ ih =>
    obtain ⟨tail,res⟩ := ih
    exact ⟨_,.next move res⟩

theorem telescope (width : p.code.length+32 < 2^63) (profile : Covered p)
    (ok : Valid p budget s) (trace : Charges p s tr qs) :
    qs.length = tr.events.length ∧ qs.sum + (usage tr.halt).left = s.gas := by
  induction trace with
  | @halt s h last =>
    have fee := paidStep ok
    rw [last] at fee
    refine ⟨rfl,?_⟩
    cases exit : h.why.exceptional with
    | true => simp [endCost,usage,exit]
    | false =>
      simp only [endCost,usage,exit,Bool.false_eq_true,↓reduceIte,List.sum_cons,List.sum_nil,Nat.add_zero]
      exact (Nat.add_comm _ _).trans (fee exit)
  | @next s t tr tail move _ ih =>
    have proper := stepExact width profile ok
    have fee := paidStep ok
    rw [move] at proper fee
    obtain ⟨len,sum⟩ := ih proper.1
    change t.gas + price p s = s.gas at fee
    exact ⟨congrArg Nat.succ len,by rw [List.sum_cons,Nat.add_assoc]; exact (Nat.add_comm _ _).trans (sum ▸ fee)⟩

end Ghost.VMFlow

#print axioms Ghost.VMFlow.paidAdvance
#print axioms Ghost.VMFlow.payment
#print axioms Ghost.VMFlow.paidStore
#print axioms Ghost.VMFlow.noChild
#print axioms Ghost.VMFlow.paidMemory
#print axioms Ghost.VMFlow.paidHandler
#print axioms Ghost.VMFlow.paidStep
#print axioms Ghost.VMFlow.charges
#print axioms Ghost.VMFlow.telescope
