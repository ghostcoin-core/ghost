import HeaderDecode

namespace Ghost.HeaderParse

def linkFields (digest : Digest) (raw : Bytes) (vs : List Bytes) : Fields :=
  ⟨digest raw,slot vs parentSlot,slot vs difficultySlot,
   integer (slot vs numberSlot),integer (slot vs timeSlot)⟩

def parse (digest : Digest) (raw : Bytes) : Result Parsed :=
  match decode raw with
  | .error why => .error why
  | .ok vs => .ok ⟨raw,linkFields digest raw vs⟩

def executionRoots (raw : Bytes) : Result (Bytes × Bytes) :=
  match decode raw with
  | .error why => .error why
  | .ok vs =>
    let tx := slot vs txSlot
    let receipt := slot vs receiptSlot
    if tx.length = 32 ∧ receipt.length = 32 then .ok (tx,receipt)
    else .error .fieldSize

def receiptHeader (digest : Digest) (raw : Bytes) : Result (Fields × Bytes) :=
  match decode raw with
  | .error why => .error why
  | .ok vs =>
    let receipt := slot vs receiptSlot
    if receipt.length = 32 then .ok (linkFields digest raw vs,receipt)
    else .error .fieldSize

def feeFields (raw : Bytes) : Option (Nat × Nat × Nat) :=
  match decode raw with
  | .error _ => none
  | .ok vs =>
    let baseFee := slot vs feeSlot
    if baseFee.length ≤ 16 then
      some (integer (slot vs gasLimitSlot),integer (slot vs gasUsedSlot),
        integer (List.replicate (16-baseFee.length) 0 ++ baseFee))
    else none

theorem parse_exact {d : Digest} {raw : Bytes} {parsed : Parsed} :
    parse d raw = .ok parsed ↔
      ∃ vs, Header raw vs ∧ parsed = ⟨raw,d raw,slot vs 0,slot vs 7,
        integer (slot vs 8),integer (slot vs 11)⟩ := by
  unfold parse
  simp only [← decode_exact,linkFields,parentSlot,difficultySlot,numberSlot,timeSlot]
  cases decode raw <;> simp [eq_comm]

theorem input_preserved {d : Digest} {raw : Bytes} {p : Parsed} (h : parse d raw = .ok p) :
    p.bytes = raw ∧ p.fields.digest = d raw := by
  obtain ⟨_,_,rfl⟩ := parse_exact.mp h
  exact ⟨rfl,rfl⟩

theorem link_bounds {d : Digest} {raw : Bytes} {p : Parsed} (h : parse d raw = .ok p) :
    p.fields.parent.length = 32 ∧ Minimal p.fields.difficulty ∧ p.fields.difficulty.length ≤ 32 ∧
      p.fields.number < 2^64 ∧ p.fields.timestamp < 2^64 := by
  obtain ⟨vs,ok,rfl⟩ := parse_exact.mp h
  have v := accepted_valid ok
  exact ⟨(slot_valid (i:=0) (r:=.fixed 32) v (by decide)).2,
    (slot_valid (i:=7) (r:=.int 32) v (by decide)).2.1,
    (slot_valid (i:=7) (r:=.int 32) v (by decide)).2.2,
    (valid_number (i:=8) (width:=8) v (by decide)).2.1,
    (valid_number (i:=11) (width:=8) v (by decide)).2.1⟩

theorem parse_error {d : Digest} {raw : Bytes} {why : Error} :
    parse d raw = .error why ↔ decode raw = .error why := by
  unfold parse
  cases decode raw <;> simp

theorem reader_errors {d : Digest} {raw : Bytes} {why : Error} (h : decode raw = .error why) :
    parse d raw = .error why ∧ executionRoots raw = .error why ∧
    receiptHeader d raw = .error why ∧ feeFields raw = none := by
  simp [parse,executionRoots,receiptHeader,feeFields,h]

theorem root_sizes {vs : List Bytes} (h : Valid vs) :
    (slot vs txSlot).length = 32 ∧ (slot vs receiptSlot).length = 32 :=
  ⟨(slot_valid (i:=txSlot) (r:=.fixed 32) h (by decide)).2,
   (slot_valid (i:=receiptSlot) (r:=.fixed 32) h (by decide)).2⟩

theorem roots_exact {raw : Bytes} {vs : List Bytes} (h : Header raw vs) :
    executionRoots raw = .ok (slot vs 4,slot vs 5) := by
  obtain ⟨tx,receipt⟩ := root_sizes (accepted_valid h)
  simp only [executionRoots,decode_exact.mpr h,tx,receipt,and_self,if_true]
  rfl

theorem receipt_exact {d : Digest} {raw : Bytes} {vs : List Bytes} (h : Header raw vs) :
    receiptHeader d raw = .ok (linkFields d raw vs,slot vs 5) := by
  have receipt := (root_sizes (accepted_valid h)).2
  simp only [receiptHeader,decode_exact.mpr h,receipt,if_true]
  rfl

theorem same_receipt {d : Digest} {raw : Bytes} {p : Parsed} {tx receipt : Bytes}
    (h : parse d raw = .ok p) (k : executionRoots raw = .ok (tx,receipt)) :
    receiptHeader d raw = .ok (p.fields,receipt) := by
  obtain ⟨vs,ok,rfl⟩ := parse_exact.mp h
  rw [roots_exact ok] at k
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok.inj k)
  exact receipt_exact ok

theorem fees_exact {raw : Bytes} {vs : List Bytes} (h : Header raw vs) :
    feeFields raw =
      if (slot vs 15).length ≤ 16 then
        some (integer (slot vs 9),integer (slot vs 10),integer (slot vs 15))
      else none := by
  simp [feeFields,decode_exact.mpr h,feeSlot,gasLimitSlot,gasUsedSlot,zero_padded]

theorem fee_range {vs : List Bytes} (h : Valid vs) :
    (slot vs 15).length ≤ 16 ↔ integer (slot vs 15) < 2^128 := by
  constructor
  · intro limit
    exact integer_width limit
  · intro amount
    have valid := (valid_number (i:=15) (width:=32) h (by decide)).1
    generalize slot vs 15 = value at *
    cases value with
    | nil => decide
    | cons x xs =>
      have lower := minimal_lower valid
      have narrow : xs.length < 16 := by
        by_cases k : 16 ≤ xs.length
        · have lo := Nat.pow_le_pow_right (n:=256) (by decide) k
          omega
        · omega
      rw [List.length_cons]; omega

theorem fee_bounds {raw : Bytes} {limit used fee : Nat}
    (h : feeFields raw = some (limit,used,fee)) :
    limit < 2^64 ∧ used < 2^64 ∧ fee < 2^128 := by
  cases k : decode raw with
  | error why => simp [feeFields,k] at h
  | ok vs =>
    have header := decode_exact.mp k
    rw [fees_exact header] at h
    split at h
    · next small =>
      simp at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      have valid := accepted_valid header
      exact ⟨(valid_number (i:=9) (width:=8) valid (by decide)).2.1,
        (valid_number (i:=10) (width:=8) valid (by decide)).2.1,
        (fee_range valid).mp small⟩
    · contradiction

#print axioms parse_exact
#print axioms input_preserved
#print axioms link_bounds
#print axioms parse_error
#print axioms reader_errors
#print axioms root_sizes
#print axioms roots_exact
#print axioms receipt_exact
#print axioms same_receipt
#print axioms fees_exact
#print axioms fee_range
#print axioms fee_bounds

end Ghost.HeaderParse
