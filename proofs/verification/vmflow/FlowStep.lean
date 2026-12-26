import FlowValid

namespace Ghost.VMFlow

variable {p : Program} {budget : Nat} {s : Machine}

theorem storeStep (frame : Admitted p budget s) :
    Proper p budget s (storeSlot p s) := by
  let key := VMMemory.back s.vm.stack 0
  let value := VMMemory.back s.vm.stack 1
  let slot := focus p key s.world.slots
  let hit := decide (key ∈ s.world.warm)
  let q := slot.cell.quote value hit
  have invariant := focused p key frame.funded
  have quote := VMCalls.quotedCounter invariant value hit
  have enough : 100 ≤ q.cost := storeCost _ _ _
  simp only [storeSlot,VMCalls.checkStore]
  split
  · exact noGas p budget s
  next price quoted =>
    have eq : price = q := by
      split at quoted
      · contradiction
      exact (Option.some.inj quoted).symm
    subst price
    let balance := s.world.counter - q.remove + q.add + q.restore
    have charged : VMCalls.StoreCharge.update
        (VMCalls.storeQuote slot.cell.original slot.cell.current value hit) s.world.counter = some balance :=
      quote.2.2
    change Proper p budget s
      (match q.update s.world.counter with
        | none => endFrame s .counterGuard
        | some counter =>
          let temp := {warm s.world key with counter}
          match VMMemory.useGas s.gas q.cost with
          | none => endFrame {s with world := temp} .noGas
          | some left => advance p {s with gas := left, world := {temp with slots := slot.write key value}} 0)
    have update : q.update s.world.counter = some balance := charged
    simp only [update]
    cases used : VMMemory.useGas s.gas q.cost with
    | none => exact failed p budget s _ (by simp)
    | some g =>
      obtain ⟨paid,rfl⟩ := VMMemory.paid.mp used
      obtain ⟨final,counter,_,bound⟩ := VMCalls.fullCounter invariant
        (value := value) (warm := hit) paid
      have same : final = balance := Option.some.inj (counter.symm.trans update)
      rw [same,← replaceCell slot key value] at bound
      exact advanceWith frame _ rfl (show s.gas-q.cost < s.gas by omega)
        frame.aligned frame.backing bound

theorem memoryStep (ok : Valid p budget s) (inside : s.vm.pc < p.code.length) (gate : admitted p s)
    (op : Mem) (normal : terminal op = false → proceeds (row (opcode p s)).handler) :
    Proper p budget s (memory p s op) := by
  let a := VMMemory.back s.vm.stack
  let out := VMMemory.charge (memoryOp op) a (accessContext s) s.mem s.gas
  let bytes := VMMemory.resizeData s.bytes out.mem.bytes
  simp only [memory]
  split
  · exact noGas p budget s
  · exact failed p budget s s.world (by simp)
  next enter =>
    obtain ⟨aligned,backing,fit,fee⟩ := expansion (op := op) ok.aligned ok.gasBound.2 ok.backing enter
    have paid : out.gas + VMMemory.surcharge (memoryOp op) a (accessContext s) ≤ s.gas := fee
    have less : out.gas ≤ s.gas := by omega
    have counter := VMCalls.afterDebit ok.funded less
    split
    next done =>
      split
      · exact ⟨less,⟨by simp,by simp,fun _ => counter⟩,by simp⟩
      · exact ⟨less,⟨by simp,by simp,by simp [Reason.success]⟩,by simp⟩
    next continuing =>
      have noReturn := Bool.eq_false_iff.mpr continuing
      have positive := continuingCost noReturn a (accessContext s)
      split
      · exact ⟨less,⟨by simp,by simp,by simp [Reason.success]⟩,by simp⟩
      · have frame : Admitted p budget s := ⟨ok,inside,gate,normal noReturn⟩
        exact advanceWith frame _ rfl (show out.gas < s.gas by omega)
          aligned ((writeLength p fit s.response).trans backing) counter

theorem releaseProgress (ok : Valid p budget s) :
    Proper p budget s (releaseFunds p s) := by
  simp only [releaseFunds]
  split
  · exact noGas p budget s
  split
  · exact failed p budget s _ (by simp)
  next left paid =>
    obtain ⟨_,rfl⟩ := VMMemory.paid.mp paid
    have less := Nat.sub_le s.gas (releasePrice p s)
    split
    · exact ⟨less,⟨by simp,by simp,by simp [Reason.success]⟩,by simp⟩
    · exact ⟨less,⟨by simp,by simp,fun _ => VMCalls.afterDebit ok.funded less⟩,by simp⟩

theorem invokeProgress (frame : Admitted p budget s) (k : VMCalls.Kind) :
    Proper p budget s (invoke p s k) := by
  simp only [invoke]
  split
  · exact noGas p budget s
  · exact failed p budget s s.world (by simp)
  next paid =>
    obtain ⟨ready,size,_,bound,_⟩ := callReady (p := p) (k := k) frame.aligned frame.gasBound.2 frame.backing paid
    let site := callSite p s k
    have less : (reply p s site).gas < s.gas := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 100)) bound
    exact advanceWith (t := resumedFrame p s site) frame _ rfl less ready size
      (VMCalls.afterDebit frame.funded (Nat.le_of_lt less))

theorem enter (ok : Valid p budget s) (inside : s.vm.pc < p.code.length) (gate : admitted p s)
    (supportedOp : decode (opcode p s) ≠ .outside) :
    Proper p budget s (execute p s (decode (opcode p s))) := by
  have link := (handler (index p s)).1
  cases kind : decode (opcode p s) with
  | outside => contradiction
  | invalid => exact failed p budget s s.world (by simp)
  | stop => exact stop ok
  | release => exact releaseProgress ok
  | invoke k =>
    simp only [compliant,kind,decide_eq_true_eq] at link
    exact invokeProgress ⟨ok,inside,gate,by rw [link.2]; decide⟩ k
  | plain op cost =>
    obtain ⟨fee,flow,_⟩ := plainCost (index p s) kind
    exact flatStep ⟨ok,inside,gate,flow⟩ op fee
  | exponent =>
    simp only [compliant,kind,decide_eq_true_eq] at link
    exact powerProgress ⟨ok,inside,gate,by rw [link]; decide⟩
  | inspect q =>
    simp only [compliant,kind,decide_eq_true_eq] at link
    exact inspectStep ⟨ok,inside,gate,by rw [link]; decide⟩ q
  | load =>
    simp only [compliant,kind,decide_eq_true_eq] at link
    exact loadStep ⟨ok,inside,gate,by rw [link]; decide⟩
  | store =>
    simp only [compliant,kind,decide_eq_true_eq] at link
    exact storeStep ⟨ok,inside,gate,by rw [link]; decide⟩
  | sized op =>
    simp only [compliant,kind,decide_eq_true_eq] at link
    apply memoryStep ok inside gate
    intro notDone
    rw [link.2]
    cases op <;> simp [terminal,proceeds,linear] at *

theorem stepExact (size : p.code.length+32 < 2^63) (valid : Covered p) (ok : Valid p budget s) :
    Proper p budget s (step p s) := by
  by_cases inside : s.vm.pc < p.code.length
  · have allowed := valid s.vm.pc inside (VMStack.reachable size ok.path).start
    simp only [step]
    split
    · exact failed p budget s s.world (by simp)
    · exact failed p budget s s.world (by simp)
    next n forbidden =>
      simp only [VMStack.nodeGate,VMStack.blocked,Bool.false_and,Bool.false_eq_true,↓reduceIte] at forbidden
      split at forbidden <;> try contradiction
      split at forbidden <;> contradiction
    next selected => exact enter ok inside selected allowed
  · rw [implicitStop ok size (Nat.le_of_not_lt inside)]
    exact stop ok

end Ghost.VMFlow

#print axioms Ghost.VMFlow.storeStep
#print axioms Ghost.VMFlow.memoryStep
#print axioms Ghost.VMFlow.releaseProgress
#print axioms Ghost.VMFlow.invokeProgress
#print axioms Ghost.VMFlow.enter
#print axioms Ghost.VMFlow.stepExact
