import TotalOps

namespace Ghost.TotalWords

theorem setBytes (x : Counter) : set32 (bytes32 x) = x := by
  simp only [set32, bytes32, readAfterWrite]

theorem bytesSet (b : StorageWord) : bytes32 (set32 b) = b := by
  simp only [set32, bytes32, writeAfterRead]

theorem readValue (b : StorageWord) : value (set32 b) = bigValue b := rfl

theorem writeValue (x : Counter) : bigValue (bytes32 x) = value x := by
  rw [← readValue, setBytes]

theorem writeExact {n : Nat} (h : n < limit) :
    bigValue (bytes32 (words n)) = n := (writeValue _).trans (fitsWords h)

theorem exactBytes (b : StorageWord) :
    bytes32 (words (bigValue b)) = b := by
  rw [← readValue, wordsValue, bytesSet]

theorem equalWords {b c : StorageWord} :
    bigValue b = bigValue c ↔ b = c := by
  constructor
  · intro same
    calc b = bytes32 (words (bigValue b)) := (exactBytes b).symm
         _ = bytes32 (words (bigValue c)) := by rw [same]
         _ = c := exactBytes c
  · exact fun h => congrArg _ h

theorem slotValue (i : Limb) : bigValue (slot i) = i.val := by
  rw [← readValue]
  simp only [set32, slot, value, blank, readAfterWrite, Fin.val_zero,
    Nat.mul_zero, Nat.add_zero]

theorem slotEq (i j : Limb) : slot i = slot j ↔ i = j := by
  rw [← equalWords, slotValue, slotValue]
  exact Fin.val_inj

theorem distinctSlots :
    slot totalIn ≠ slot totalOut ∧ slot totalIn ≠ slot totalEscrow ∧
    slot totalOut ≠ slot totalEscrow := by
  simp only [ne_eq, slotEq]
  decide

#print axioms setBytes
#print axioms bytesSet
#print axioms readValue
#print axioms writeValue
#print axioms writeExact
#print axioms exactBytes
#print axioms equalWords
#print axioms slotValue
#print axioms slotEq
#print axioms distinctSlots

end Ghost.TotalWords
