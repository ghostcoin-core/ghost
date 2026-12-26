import FlowProfile

namespace Ghost.VMFlow

open Ghost.VMCalls (Within readIn readRegion copyOut writeRegion)
open Ghost.VMMemory (Args low)

theorem paddedSize (xs : List UInt8) (i n : Nat) :
    (padded xs i n).length = n ∧
    (padded xs i n).take ((xs.drop i).take n).length = (xs.drop i).take n := by
  constructor
  · simp [padded]
    omega
  · simp [padded]

theorem encodeSize (n x : Nat) : (encode n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [encode,ih]

theorem bigEndian {n x : Nat} (fits : x < 256^n) :
    VMStack.numeric (encode n x) = x := by
  induction n generalizing x with
  | zero =>
    rw [Nat.pow_zero] at fits
    exact (show x = 0 by omega).symm
  | succ n ih =>
    have smaller : x/256 < 256^n := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 256)]
      rwa [Nat.pow_succ] at fits
    have front := ih smaller
    unfold VMStack.numeric at *
    simp only [encode,List.foldl_append,List.foldl_cons,List.foldl_nil,front,
      VMStack.appendByte]
    change (x / 256) * 256 + x % 256 = x
    omega

theorem wordRoundTrip (m : List UInt8) (i x : Nat)
    (room : i+32 ≤ m.length) (word : x < modulus) :
    let changed := copyOut m (encode 32 x) i 32
    VMStack.numeric (readIn changed i 32) = x := by
  have fits : x < 256^32 := word
  have part := VMCalls.copySegments room (encode 32 x)
  have full : (copyOut m (encode 32 x) i 32).length > i := by rw [part.1]; omega
  have copied := part.2.2.1
  rw [encodeSize,Nat.min_self,List.take_of_length_le (Nat.le_of_eq (encodeSize 32 x))] at copied
  simp [readIn,full,copied,bigEndian fits]

def Backed (op : Mem) (a : Args) (data : List UInt8) :=
  ∀ i n, (i,n) ∈ VMMemory.spans a (memoryOp op).shape → Within data i n

theorem writeLength {op : Mem} {data : List UInt8} {a : Args} (p : Program)
    (ok : Backed op a data) : (writeMem p op a data).length = data.length := by
  cases op with
  | load | ret | revert => rfl
  | store =>
    have fit := ok (a 0) 32 (by simp [memoryOp,VMMemory.spans])
    exact (writeRegion fit (encode 32 (a 1))).1
  | store8 => simp [writeMem]
  | move =>
    have fit := ok (a 0) (a 2) (by simp [memoryOp,VMMemory.spans])
    exact (writeRegion fit (readIn data (low (a 1)) (low (a 2)))).1
  | dataCopy =>
    have fit := ok (a 0) (a 2) (by simp [memoryOp,VMMemory.spans])
    exact (writeRegion fit (padded p.data (sourceOffset (a 1)) (low (a 2)))).1
  | codeCopy =>
    have fit := ok (a 0) (a 2) (by simp [memoryOp,VMMemory.spans])
    exact (writeRegion fit (padded p.code (sourceOffset (a 1)) (low (a 2)))).1

theorem sliceResult {op : Mem} {data : List UInt8} {a : Args}
    (ok : Backed op a data) (done : terminal op) :
    let output := readIn data (low (a 0)) (low (a 1))
    output = (data.drop (a 0)).take (a 1) ∧ output.length = a 1 := by
  have span := ok (a 0) (a 1) (by
    cases op <;> simp [terminal,memoryOp,VMMemory.spans] at done ⊢)
  obtain ⟨part,width⟩ := readRegion span
  exact ⟨part,(congrArg List.length part).trans width⟩

theorem expansion {op : Mem} {s : Machine}
    (ready : VMMemory.Ready s.mem) (width : s.gas < VMMemory.modulus) (backing : s.bytes.length = s.mem.bytes)
    (enter : (VMMemory.charge (memoryOp op) (VMMemory.back s.vm.stack) {} s.mem s.gas).status = .enter) :
    let a := VMMemory.back s.vm.stack
    let charge := VMMemory.charge (memoryOp op) a {} s.mem s.gas
    let data := VMMemory.resizeData s.bytes charge.mem.bytes
    VMMemory.Ready charge.mem ∧ data.length = charge.mem.bytes ∧ Backed op a data ∧
      charge.gas + (memoryOp op).constant ≤ s.gas := by
  let a := VMMemory.back s.vm.stack
  let out := VMMemory.charge (memoryOp op) a {} s.mem s.gas
  let data := VMMemory.resizeData s.bytes out.mem.bytes
  have included := (dynamicCost op).1
  obtain ⟨valid,larger,_,cost⟩ := VMMemory.stepReady included ready width enter
  have len : data.length = out.mem.bytes :=
    (VMMemory.resizedData s.bytes out.mem.bytes).2.trans (Nat.max_eq_right (by rw [backing]; exact larger))
  refine ⟨valid,len,?_,?_⟩
  · intro i n member
    have fit := VMMemory.fitted included ready width enter member
    unfold Within
    rw [len]
    exact fit
  · unfold VMMemory.surcharge at cost
    omega

end Ghost.VMFlow

#print axioms Ghost.VMFlow.paddedSize
#print axioms Ghost.VMFlow.encodeSize
#print axioms Ghost.VMFlow.bigEndian
#print axioms Ghost.VMFlow.wordRoundTrip
#print axioms Ghost.VMFlow.writeLength
#print axioms Ghost.VMFlow.sliceResult
#print axioms Ghost.VMFlow.expansion
