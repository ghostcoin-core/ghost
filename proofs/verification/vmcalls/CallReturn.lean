import CallGas
import MemGrowth

namespace Ghost.VMCalls

variable {s : Site} {mem data : List UInt8} {offset size : Nat}

theorem copyZero (mem data : List UInt8) (offset : Nat) : copyOut mem data offset 0 = mem := by
  simp [copyOut]

theorem emptyOutput (mem : List UInt8) (offset size : Nat) :
    copyOut mem [] offset size = mem := by
  simp [copyOut]

theorem copySegments (fit : offset+size ≤ mem.length) (data : List UInt8) :
    let n := min data.length size
    let updated := copyOut mem data offset size
    updated.length = mem.length ∧ updated.take offset = mem.take offset ∧
    (updated.drop offset).take n = data.take n ∧
    updated.drop (offset+n) = mem.drop (offset+n) := by
  by_cases empty : size = 0
  · subst size
    simp [copyOut]
  have prefixLen : (mem.take offset).length = offset := List.length_take_of_le (by omega)
  have dataLen : (data.take (min data.length size)).length = min data.length size :=
    List.length_take_of_le (by omega)
  simp only [copyOut,if_pos (by omega : size > 0),List.length_append,prefixLen,dataLen,List.length_drop]
  refine ⟨by omega,?_,?_,?_⟩
  · rw [List.append_assoc,List.take_append_of_le_length (Nat.le_of_eq prefixLen.symm)]
    exact List.take_of_length_le (Nat.le_of_eq prefixLen)
  · rw [List.append_assoc,List.drop_append_of_le_length (Nat.le_of_eq prefixLen.symm),
      List.drop_eq_nil_of_le (Nat.le_of_eq prefixLen),List.nil_append,
      List.take_append_of_le_length (Nat.le_of_eq dataLen.symm)]
    exact List.take_of_length_le (Nat.le_of_eq dataLen)
  · have length : (mem.take offset ++ data.take (min data.length size)).length =
        offset + min data.length size := by rw [List.length_append,prefixLen,dataLen]
    rw [List.drop_append_of_le_length (Nat.le_of_eq length.symm),
        List.drop_eq_nil_of_le (Nat.le_of_eq length),List.nil_append]

def Within (mem : List UInt8) (offset size : Nat) :=
  size = 0 ∨ (offset < 2^63 ∧ size < 2^63 ∧ offset+size ≤ mem.length)

theorem lowRegion (fit : Within mem offset size) :
    size = 0 ∨ (VMMemory.low offset = offset ∧ VMMemory.low size = size ∧ offset+size ≤ mem.length) := by
  rcases fit with z|⟨x,y,span⟩
  · exact .inl z
  · have bound : 2^63 < VMMemory.modulus := by decide
    exact .inr ⟨VMMemory.lowSmall (Nat.lt_trans x bound),VMMemory.lowSmall (Nat.lt_trans y bound),span⟩

theorem readRegion (fit : Within mem offset size) :
    readIn mem (VMMemory.low offset) (VMMemory.low size) = (mem.drop offset).take size ∧
      ((mem.drop offset).take size).length = size := by
  rcases lowRegion fit with z|⟨x,y,span⟩
  · subst size
    simp [readIn,VMMemory.low]
  · rw [x,y]
    by_cases empty : size = 0
    · simp [readIn,empty]
    · simp [readIn,empty,show mem.length > offset by omega]
      omega

theorem writeRegion (fit : Within mem offset size) (data : List UInt8) :
    let updated := copyOut mem data (VMMemory.low offset) (VMMemory.low size)
    let n := min data.length size
    updated.length = mem.length ∧ updated.take offset = mem.take offset ∧
    (updated.drop offset).take n = data.take n ∧
    updated.drop (offset+n) = mem.drop (offset+n) := by
  rcases lowRegion fit with z|⟨x,y,span⟩
  · subst size
    simp [copyOut,VMMemory.low]
  · rw [x,y]
    exact copySegments span data

theorem regions (paid : Funded s) (full : mem.length = (debit s).mem.bytes) :
    Within mem (s.args (inputAt s.kind)) (s.args (inputAt s.kind+1)) ∧
    Within mem (s.args (outputAt s.kind)) (s.args (outputAt s.kind+1)) := by
  have safe {i n : Nat} (included : (i,n) ∈ VMMemory.spans s.args (effect s.kind).shape) :
      Within mem i n := by
    unfold Within
    rw [full]
    exact VMMemory.fitted (member s.kind) paid.ready paid.width paid.charged included
  constructor <;> apply safe <;> rw [(priced s.kind).2.2.1] <;> simp [VMMemory.spans]

theorem inputLength (paid : Funded s) (full : mem.length = (debit s).mem.bytes) :
    (inputs s.kind s.args mem).length = s.args (inputAt s.kind+1) := by
  obtain ⟨part,size⟩ := readRegion (regions paid full).1
  rw [inputs,part,size]

theorem outputLength (paid : Funded s) (full : mem.length = (debit s).mem.bytes) (r : Returned) :
    (finish s.kind s.args (debit s) mem r).memory.length = mem.length := by
  simp only [finish]
  split
  · exact (writeRegion (regions paid full).2 _).1
  · rfl

theorem response (s : Site) (mem : List UInt8) (r : Returned) :
    let out := finish s.kind s.args (debit s) mem r
    (out.flag = 1 ↔ r.result = some .success) ∧
    (out.flag = 0 ↔ r.result ≠ some .success) ∧ out.returnData = r.data ∧
    ((r.result = none ∨ r.result = some .exception) → out.memory = mem) ∧
    ((r.result = some .success ∨ r.result = some .revert) →
      out.memory = copyOut mem r.data (VMMemory.low (s.args (outputAt s.kind)))
        (VMMemory.low (s.args (outputAt s.kind+1)))) := by
  cases e : r.result with
  | none => simp [finish,e]
  | some why => cases why <;> simp [finish,e,writeRevert]

end Ghost.VMCalls

#print axioms Ghost.VMCalls.copyZero
#print axioms Ghost.VMCalls.emptyOutput
#print axioms Ghost.VMCalls.copySegments
#print axioms Ghost.VMCalls.lowRegion
#print axioms Ghost.VMCalls.readRegion
#print axioms Ghost.VMCalls.writeRegion
#print axioms Ghost.VMCalls.regions
#print axioms Ghost.VMCalls.inputLength
#print axioms Ghost.VMCalls.outputLength
#print axioms Ghost.VMCalls.response
