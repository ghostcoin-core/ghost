import VMScan

namespace Ghost.VMStack

def kinds : List Nat := [1,2,3,4,5,6,7,8,16]

def bitAt (bits : Bytes) (pos : Nat) : Bool := (bits (pos/8)).testBit (pos%8)
def Clear (bits : Bytes) (pos : Nat) : Prop := ∀ i ≥ pos, bitAt bits i = false
def Bounded (bits : Bytes) : Prop := ∀ i, bits i < 256

theorem segment (bits : Bytes) (pos : Nat) :
    codeSegment bits pos = !bitAt bits pos := by
  unfold codeSegment bitAt
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (bits (pos/8) / 2^(pos%8)) with z|o <;> simp [*]

def byteFacts (n off j : Nat) : Prop :=
  (slotMask n off j).getD 0 = (bitGroup n off >>> (8*j)) % 256 ∧
    ((slotMask n off j).isSome = true → 8*j ≤ off+n)

instance (n off j : Nat) : Decidable (byteFacts n off j) := by unfold byteFacts; infer_instance

theorem pieces : kinds.all (fun n => (List.range 8).all (fun off =>
    (List.range 3).all (fun j => decide (byteFacts n off j)))) = true := by decide

theorem piece {n off j : Nat} (size : n ∈ kinds) (offset : off < 8) (slot : j < 3) :
    byteFacts n off j := by
  have ok := List.all_eq_true.mp pieces n size
  have here := List.all_eq_true.mp ok off (List.mem_range.mpr offset)
  exact of_decide_eq_true (List.all_eq_true.mp here j (List.mem_range.mpr slot))

theorem beyondChunk {j : Nat} (n off : Nat) (later : 3 ≤ j) :
    slotMask n off j = none := by
  simp [slotMask,show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega]

theorem spanBytes {n off j : Nat} (size : n ∈ kinds) (offset : off < 8)
    {v : Nat} (value : slotMask n off j = some v) :
    8*j ≤ off+n ∧ v < 256 := by
  have slot : j < 3 := by
    apply Classical.byContradiction
    intro rest
    rw [beyondChunk n off (by omega)] at value
    contradiction
  obtain ⟨part,room⟩ := piece size offset slot
  rw [value] at part room
  exact ⟨room rfl, show (some v).getD 0 < 256 by rw [part]; exact Nat.mod_lt _ (by decide)⟩

theorem byteBounded {bits : Bytes} {n pos : Nat} (size : n ∈ kinds) (bound : Bounded bits) :
    Bounded (storeChunk bits pos n) := by
  intro i
  unfold storeChunk
  split
  · exact bound i
  split
  · exact bound i
  next v value =>
    have fits := (spanBytes size (Nat.mod_lt _ (by decide)) value).2
    split
    · exact Nat.or_lt_two_pow (n := 8) (bound i) fits
    · exact fits

theorem maskPosition {n off j i : Nat} (size : n ∈ kinds) (offset : off < 8) (bit : i < 8) :
    ((slotMask n off j).getD 0).testBit i = decide (off ≤ 8*j+i ∧ 8*j+i < off+n) := by
  by_cases slot : j < 3
  · rw [(piece size offset slot).1,show 256 = 2^8 by decide,Nat.testBit_mod_two_pow,
        decide_eq_true bit,Bool.true_and,Nat.testBit_shiftRight,masksExact n off size offset,
        Nat.mul_comm,Nat.testBit_two_pow_mul,Nat.testBit_two_pow_sub_one]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  · have stop : n ≤ 16 := by simp [kinds] at size; omega
    rw [beyondChunk n off (by omega)]
    simp [show ¬ 8*j+i < off+n by omega]

-- Replacement in later bytes is equivalent to OR on these reads.
-- Every such bit was clear when the chunk began.
theorem chunkBit {bits : Bytes} {n pos : Nat} (size : n ∈ kinds)
    (empty : Clear bits pos) (target : Nat) :
    bitAt (storeChunk bits pos n) target =
      (bitAt bits target || decide (pos ≤ target ∧ target < pos+n)) := by
  by_cases early : target/8 < pos/8
  · simp [bitAt,storeChunk,early,show ¬pos ≤ target by omega]
  let j := target/8 - pos/8
  have known := maskPosition (j := j) size (Nat.mod_lt pos (by decide : 0 < 8))
                   (Nat.mod_lt target (by decide : 0 < 8))
  have index : 8*j + target%8 + pos/8*8 = target := by unfold j; omega
  have same : (pos%8 ≤ 8*j+target%8 ∧ 8*j+target%8 < pos%8+n) ↔
                (pos ≤ target ∧ target < pos+n) := by omega
  simp only [same] at known
  rw [← known]
  unfold bitAt storeChunk
  rw [if_neg early]
  cases slotMask n (pos%8) (target/8 - pos/8) with
  | none => simp
  | some v =>
    by_cases low : target/8 = pos/8
    · simp only [Option.getD,low,↓reduceIte,Nat.testBit_or]
    · have clear := empty target (by omega)
      unfold bitAt at clear
      simp [low,clear]

theorem chunkClear {bits : Bytes} {n pos : Nat} (size : n ∈ kinds) (empty : Clear bits pos) :
    Clear (storeChunk bits pos n) (pos+n) := by
  intro i later
  rw [chunkBit size empty,empty _ (by omega)]
  simp [Nat.not_lt_of_ge later]

def FitChunk (bytes pos n : Nat) : Prop :=
  ∀ j v, slotMask n (pos%8) j = some v → pos/8+j < bytes

def FitGroups (bytes pos : Nat) : List Nat → Prop
  | [] => True
  | n :: ns => FitChunk bytes pos n ∧ FitGroups bytes (pos+n) ns

theorem chunks {bits : Bytes} {pos len : Nat} {ns : List Nat}
    (sizes : ∀ n ∈ ns, n ∈ kinds) (empty : Clear bits pos) (bound : Bounded bits)
    (room : pos + ns.sum ≤ len + 32) :
    FitGroups (len/8 + 1 + 4) pos ns ∧
    Bounded (storeGroups bits pos ns) ∧ Clear (storeGroups bits pos ns) (pos + ns.sum) ∧
    ∀ i, bitAt (storeGroups bits pos ns) i = (bitAt bits i || marked i pos ns) := by
  induction ns generalizing bits pos with
  | nil => simp [FitGroups,storeGroups,bound,empty,marked]
  | cons n ns ih =>
    have size := sizes n (by simp)
    rw [List.sum_cons] at room
    have fit : FitChunk (len/8 + 1 + 4) pos n := by
      intro j v value
      have span := (spanBytes size (Nat.mod_lt pos (by decide)) value).1
      omega
    obtain ⟨next,small,clear,read⟩ := ih (fun k h => sizes k (by simp [h]))
      (chunkClear size empty) (byteBounded size bound) (by omega)
    rw [FitGroups,storeGroups,List.sum_cons,← Nat.add_assoc]
    refine ⟨⟨fit,next⟩,small,clear,?_⟩
    intro i
    rw [read,chunkBit size empty,marked,Bool.or_assoc]

end Ghost.VMStack

#print axioms Ghost.VMStack.segment
#print axioms Ghost.VMStack.pieces
#print axioms Ghost.VMStack.piece
#print axioms Ghost.VMStack.beyondChunk
#print axioms Ghost.VMStack.spanBytes
#print axioms Ghost.VMStack.byteBounded
#print axioms Ghost.VMStack.maskPosition
#print axioms Ghost.VMStack.chunkBit
#print axioms Ghost.VMStack.chunkClear
#print axioms Ghost.VMStack.chunks
