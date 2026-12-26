import PageLayout

namespace Ghost.SnapshotPages

def Note.valid (n : Note) :=
  n.leaf.length = hashBytes ∧ n.payload.length = noteBytes ∧
  ∀ salt, n.salt = some salt → salt.length = saltBytes

-- Number is the eight encoded height bytes. Fixed-width encoding and
-- decoding of the number itself remain in the standard library.
def stored (number : Bytes) (n : Note) :=
  number ++ (n.leaf ++ (n.payload ++ n.salt.getD []))

theorem storedWidths (raw : Bytes) :
    (storedValue raw).isSome = true ↔ raw.length = 420 ∨ raw.length = 436 := by
  unfold storedValue storedSize saltedSize
  split <;> simp <;> omega

theorem storedRoundTrip (number : Bytes) (n : Note)
    (numberWidth : number.length = 8) (valid : n.valid) :
    storedValue (stored number n) = some (number, n) := by
  obtain ⟨leaf, note, salt⟩ := valid
  have h0 : (stored number n).take 8 = number := List.take_left' numberWidth
  have h1 : (stored number n).drop 8 = n.leaf ++ (n.payload ++ n.salt.getD []) :=
    List.drop_left' numberWidth
  have h2 : (stored number n).drop (8 + hashBytes) = n.payload ++ n.salt.getD [] := by
    rw [← List.drop_drop, h1, List.drop_left' leaf]
  have h3 : (stored number n).drop storedSize = n.salt.getD [] := by
    rw [show storedSize = (8 + hashBytes) + noteBytes by decide,
        ← List.drop_drop, h2, List.drop_left' note]
  have len : (stored number n).length = storedSize + (n.salt.getD []).length := by
    simp [stored, leaf, note, numberWidth, storedSize, hashBytes, noteBytes]
    omega
  unfold storedValue
  rw [h0, h1, h2, h3, List.take_left' leaf, List.take_left' note, len]
  cases n with
  | mk l b s =>
    cases s with
    | none => simp [storedSize, saltedSize]
    | some v => simp [salt v rfl, storedSize, saltedSize, saltBytes]

theorem packedWidth (n : Note) (valid : n.valid) : (packed n).length = noteSize := by
  obtain ⟨leaf, note, salt⟩ := valid
  unfold packed
  cases h : n.salt with
  | none => simp [leaf, note, hashBytes, noteBytes, noteSize, saltBytes]
  | some s => simp [leaf, note, salt s h, hashBytes, noteBytes, noteSize, saltBytes]

theorem packedLeaf (n : Note) (valid : n.valid) :
    (packed n).take hashBytes = n.leaf := by
  rw [packed, List.append_assoc, List.take_left' valid.1]

theorem noteTag (n : Note) (valid : n.valid) :
    copiedTag (packed n) = n.payload.take tagBytes := by
  unfold copiedTag packed
  rw [List.append_assoc, List.drop_left' valid.1]
  exact List.take_append_of_le_length (by rw [valid.2.1]; decide)

theorem tagWidth (n : Note) (valid : n.valid) :
    (copiedTag (packed n)).length = tagBytes := by
  rw [noteTag n valid, List.length_take, valid.2.1]
  decide

theorem noSlabOverlap (width i j count : Nat) (ij : i < j) (live : j < count) :
    (i+1) * width ≤ j * width ∧ (j+1) * width ≤ count * width := by
  exact ⟨Nat.mul_le_mul_right _ ij, Nat.mul_le_mul_right _ live⟩

theorem noteAllocation (count : Nat) (cap : count ≤ maxNotes) :
    count * noteSize < 2^63 := by
  unfold maxNotes noteSize at *
  omega

#print axioms storedWidths
#print axioms storedRoundTrip
#print axioms packedWidth
#print axioms packedLeaf
#print axioms noteTag
#print axioms tagWidth
#print axioms noSlabOverlap
#print axioms noteAllocation

end Ghost.SnapshotPages
