import FlowMirror

namespace Ghost.VMFlow

open Ghost.Rollback (Account Reference)
open Ghost.VMCalls (Work copyRun storeWork)
open Ghost.VMMemory (back)

-- Before the cold surcharge the Go callback has already computed a
-- valid memory quote and the word charge. A later failure still leaves
-- a tentative address entry for the frame snapshot to undo.
def copyProbe (s : Machine) : Bool :=
  let a := back s.vm.stack
  let op := memoryOp .extCopy
  let inner := do
    let size ← VMMemory.rounded a op.shape
    let quote ← VMMemory.memoryGas s.mem size
    VMMemory.dynamicBase a {} quote.fee (.perWord 3 3 false)
  decide (warmPrice ≤ s.gas) && inner.isSome

-- Project to StateDB calls of the supplied interpreter. The dynamic gas
-- hook precedes the second gas check, including on an unfunded SSTORE.
def edits (p : Program) (a : Nat) (s : Machine) : Instruction → Work
  | .load => .edit (.slot a (back s.vm.stack 0))
  | .store =>
    let key := back s.vm.stack 0
    let cell := (focus p key s.world.slots).cell
    storeWork s.gas false cell (back s.vm.stack 1) s.world.counter a key (decide (key ∈ s.world.warm))
  | .release =>
    if s.gas < releaseBase then .skip else .edit (.address (owner s))
  | .inspect _ =>
    if warmPrice ≤ s.gas then .edit (.address (owner s)) else .skip
  | .sized op =>
    let out := VMMemory.charge (memoryOp op) (back s.vm.stack) (accessContext s) s.mem s.gas
    if op = .extCopy then
      if copyProbe s then .edit (.address (owner s)) else .skip
    else if out.status = .enter ∧ op.topics.isSome then
      .edit (.log p.context.transaction s.world.logs.length)
    else .skip
  | .plain .tstore fee =>
    if fee ≤ s.gas then .edit (.transient a (back s.vm.stack 0) (back s.vm.stack 1)) else .skip
  | _ => .skip

def actions (p : Program) (a : Nat) (s : Machine) :=
  match VMStack.nodeGate (row (opcode p s)) {} s.vm.stack.length with
  | .execute => edits p a s (decode (opcode p s))
  | _ => Work.skip

-- No commitment to the visibility of tentative changes after a failed
-- halt is required. The outer snapshot discards *all* edits in that case.
def Mirrored (p : Program) (a : Nat) (base : Account) (r : Reference) : Step → Prop
  | .next t => Mirror p a base t.world (view r)
  | .halt h => h.why.success → Mirror p a base h.world (view r)

variable {p : Program} {a : Nat} {base : Account} {s : Machine} {r : Reference} {budget : Nat}

theorem mirrorAdvance (sync : Mirror p a base s.world (view r)) (n : Nat) :
    Mirrored p a base r (advance p s n) := by
  unfold advance
  split
  · exact sync
  · exact fun h => by contradiction

theorem mirrorPlain (sync : Mirror p a base s.world (view r)) (op : Flat) (fee : Nat) :
    Mirrored p a base (copyRun r (edits p a s (.plain op fee))) (ordinary p s op fee) := by
  unfold ordinary
  split
  · exact fun h => by contradiction
  next left paid =>
    split
    next cancelled =>
      simp [interrupted] at cancelled
      rcases cancelled.2 with rfl|rfl <;> exact fun _ => sync
    · apply mirrorAdvance
      have enough := (VMMemory.paid.mp paid).1
      cases op <;> try exact sync
      simp only [edits,if_pos enough]
      exact mirrorTransient sync _ _

theorem mirrorLoad (sync : Mirror p a base s.world (view r)) :
    Mirrored p a base (copyRun r (edits p a s .load)) (loadSlot p s) := by
  simp only [loadSlot]
  split
  · exact fun h => by contradiction
  · apply mirrorAdvance
    exact mirrorWarm sync _

theorem mirrorWrite (sync : Mirror p a base s.world (view r)) (ok : Valid p budget s) :
    Mirrored p a base (copyRun r (edits p a s .store)) (storeSlot p s) := by
  let key := back s.vm.stack 0
  let value := back s.vm.stack 1
  let slot := focus p key s.world.slots
  let hit := decide (key ∈ s.world.warm)
  let q := slot.cell.quote value hit
  simp only [storeSlot,VMCalls.checkStore]
  split
  · exact fun h => by contradiction
  next charge quoted =>
    have eq : charge = q := by
      split at quoted
      · contradiction
      exact (Option.some.inj quoted).symm
    have started : ¬s.gas ≤ VMCalls.sentry := by
      split at quoted
      · contradiction
      assumption
    subst charge
    split
    · exact fun h => by contradiction
    next n updated =>
      split
      · exact fun h => by contradiction
      next left paid =>
        have funded : q.cost ≤ s.gas := (VMMemory.paid.mp paid).1
        have done : VMCalls.failedWrite s.gas false slot.cell value hit = false := by
          simp only [VMCalls.failedWrite,Bool.or_false]
          exact decide_eq_false (Nat.not_lt.mpr funded)
        change Mirrored p a base
          (copyRun r (storeWork s.gas false slot.cell value s.world.counter a key hit)) _
        rw [storeWork,if_neg started,done]
        have width : (warm s.world key).counter < VMMemory.modulus := VMCalls.counterRoom ok.funded
        apply mirrorAdvance
        exact mirrorStore (mirrorPrice (mirrorWarm sync key) width updated) key value

theorem copyInner {a : VMMemory.Args} {c : VMMemory.Context} {fee price : Nat}
    (done : VMMemory.dynamicBase a c fee (.perWord 3 3 true) = some price) :
    (VMMemory.dynamicBase a {} fee (.perWord 3 3 false)).isSome := by
  by_cases huge : a 3 ≥ VMMemory.modulus
  · simp [VMMemory.dynamicBase,huge] at done
  cases words : VMMemory.safeMul (VMMemory.wordCount (a 3)) 3 with
  | none => simp [VMMemory.dynamicBase,huge,words] at done
  | some w =>
    cases subtotal : VMMemory.safeAdd fee w with
    | none => simp [VMMemory.dynamicBase,huge,words,subtotal] at done
    | some n => simp [VMMemory.dynamicBase,huge,words,subtotal]

theorem probed (entered :
    (VMMemory.charge (memoryOp .extCopy) (back s.vm.stack) (accessContext s) s.mem s.gas).status = .enter) :
    copyProbe s := by
  simp only [VMMemory.charge,memoryOp] at entered
  split at entered
  · contradiction
  next budget paid =>
    have initial : warmPrice ≤ s.gas := (VMMemory.paid.mp paid).1
    split at entered
    · contradiction
    next size rounded =>
      split at entered
      · contradiction
      split at entered
      · contradiction
      next quote priced =>
        split at entered
        · contradiction
        next amount done =>
          simpa [copyProbe,initial,memoryOp,rounded,priced] using copyInner done

-- The passive trace of digest inputs is outside the StateDB journal.
theorem traceOnly {w : World} (sync : Mirror p a base w (view r)) (requests : List (List UInt8)) :
    Mirror p a base {w with requests} (view r) :=
  ⟨sync.storage,sync.warm,sync.transit,sync.counter,sync.logs,sync.size,sync.addresses⟩

theorem mirrorMemory (sync : Mirror p a base s.world (view r)) (op : Mem) :
    Mirrored p a base (copyRun r (edits p a s (.sized op))) (memory p s op) := by
  simp only [memory]
  split
  · exact fun h => by contradiction
  · exact fun h => by contradiction
  next enter =>
    split
    next term =>
      have none : op.topics = .none := by cases op <;> simp [terminal,Mem.topics] at *
      have internal : op ≠ .extCopy := by intro eq; subst op; contradiction
      simp only [edits,if_neg internal,none,Option.isSome_none,Bool.false_eq_true,and_false,↓reduceIte]
      exact fun _ => sync
    · split
      · exact fun h => by contradiction
      · apply mirrorAdvance
        by_cases external : op = .extCopy
        · subst op
          simp only [edits,probed enter,↓reduceIte]
          exact mirrorAddress sync (owner s)
        cases topic : op.topics with
        | none =>
          simp only [edits,topic,Option.isSome_none,Bool.false_eq_true,and_false,↓reduceIte,
            afterMemory,emit,if_neg external]
          exact traceOnly sync _
        | some n =>
          simp only [edits,topic,Option.isSome_some,enter,and_self,↓reduceIte,afterMemory,
            emit,if_neg external]
          exact traceOnly (mirrorLog sync _) _

theorem mirrorInspect (sync : Mirror p a base s.world (view r)) (q : Query) :
    Mirrored p a base (copyRun r (edits p a s (.inspect q))) (inspectAccount p s q) := by
  simp only [inspectAccount]
  split
  · exact fun h => by contradiction
  next g used =>
    have bound : warmPrice ≤ addressPrice s.world (owner s) := by
      unfold addressPrice; split <;> decide
    have canPay := Nat.le_trans bound (VMMemory.paid.mp used).1
    simp only [edits,if_pos canPay]
    apply mirrorAdvance
    exact mirrorAddress sync _

theorem mirrorHandler (sync : Mirror p a base s.world (view r)) (ok : Valid p budget s)
    (i : Instruction) :
    Mirrored p a base (copyRun r (edits p a s i)) (execute p s i) := by
  cases i with
  | plain op cost => exact mirrorPlain sync op cost
  | exponent =>
    simp only [execute,exponentiate,edits,copyRun]
    split
    · exact fun h => by contradiction
    · apply mirrorAdvance
      exact sync
  | release =>
    simp only [execute,releaseFunds,edits]
    split
    · exact fun h => by contradiction
    split
    · exact fun h => by contradiction
    split
    · exact fun h => by contradiction
    · exact fun _ => mirrorAddress sync _
  | inspect q => exact mirrorInspect sync q
  | sized op => exact mirrorMemory sync op
  | load => exact mirrorLoad sync
  | store => exact mirrorWrite sync ok
  | stop => exact fun _ => sync
  | invalid | outside => exact fun h => by contradiction

theorem mirrorStep (sync : Mirror p a base s.world (view r)) (ok : Valid p budget s) :
    Mirrored p a base (copyRun r (actions p a s)) (step p s) := by
  simp only [step,actions,opcode]
  cases VMStack.nodeGate (row (VMStack.getOp p.code s.vm.pc)) {} s.vm.stack.length with
  | execute => exact mirrorHandler sync ok _
  | _ => exact fun h => by contradiction

end Ghost.VMFlow

#print axioms Ghost.VMFlow.mirrorAdvance
#print axioms Ghost.VMFlow.mirrorPlain
#print axioms Ghost.VMFlow.mirrorLoad
#print axioms Ghost.VMFlow.mirrorWrite
#print axioms Ghost.VMFlow.copyInner
#print axioms Ghost.VMFlow.probed
#print axioms Ghost.VMFlow.traceOnly
#print axioms Ghost.VMFlow.mirrorMemory
#print axioms Ghost.VMFlow.mirrorInspect
#print axioms Ghost.VMFlow.mirrorHandler
#print axioms Ghost.VMFlow.mirrorStep
