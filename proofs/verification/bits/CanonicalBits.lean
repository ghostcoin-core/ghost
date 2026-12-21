import BitRows

namespace Ghost.Bits

variable {v : Row}

theorem highPart (v : Row) : partialValue v 31 =
    partialValue v 27 + v 27 * 134217728 + v 28 * 268435456 +
      v 29 * 536870912 + v 30 * 1073741824 := rfl

theorem allFour (bits : binary v) :
    product v * v 30 = 1 ↔ v 27 = 1 ∧ v 28 = 1 ∧ v 29 = 1 ∧ v 30 = 1 := by
  rcases helperRange bits with g|g
  · rw [g,Nat.zero_mul]
    have different : ¬ (v 27 = 1 ∧ v 28 = 1 ∧ v 29 = 1) := by
      rintro ⟨a,b,c⟩
      simp [product,a,b,c] at g
    omega
  · rw [g,Nat.one_mul]
    have all : v 27 = 1 ∧ v 28 = 1 ∧ v 29 = 1 := by
      have a := bits 27 (by decide)
      have b := bits 28 (by decide)
      have c := bits 29 (by decide)
      have x : v 27 ≠ 0 := by intro z; simp [product,z] at g
      have y : v 28 ≠ 0 := by intro z; simp [product,z] at g
      have z : v 29 ≠ 0 := by intro z; simp [product,z] at g
      omega
    simp [all.1,all.2.1,all.2.2]

theorem guardIff (bits : binary v) (fixed : v 31 = product v) :
    guardValue v % modulus = 0 ↔ partialValue v 31 < modulus := by
  have low := prefixBound bits (show 27 ≤ 31 by decide)
  have a := bits 27 (by decide)
  have b := bits 28 (by decide)
  have c := bits 29 (by decide)
  have d := bits 30 (by decide)
  have link := allFour bits
  rw [(translated v).2.1,highPart,fixed]
  by_cases full : product v * v 30 = 1
  · rw [full,Nat.one_mul]
    have set := link.mp full
    unfold modulus
    omega
  · have zero : product v * v 30 = 0 := by
      rcases helperRange bits with p|p
      · rw [p,Nat.zero_mul]
      · rw [p,Nat.one_mul] at full ⊢
        omega
    rw [zero,Nat.zero_mul,Nat.zero_mod]
    unfold modulus
    omega

theorem canonical (fit : bounded v) :
    assertions v ↔ binary v ∧ v 31 = product v ∧ reconstruction v < modulus := by
  constructor
  · intro ok
    have bits := binaryRows fit ok
    have aux := helper fit ok
    exact ⟨bits,aux,by rw [(translated v).1]; exact (guardIff bits aux).mp ok.2.2⟩
  · rintro ⟨bits,aux,small⟩
    rw [(translated v).1] at small
    exact ⟨fun i lt => (bitExact (fit i (by omega))).mpr (bits i lt),
      by rw [aux],(guardIff bits aux).mpr small⟩

end Ghost.Bits

#print axioms Ghost.Bits.highPart
#print axioms Ghost.Bits.allFour
#print axioms Ghost.Bits.guardIff
#print axioms Ghost.Bits.canonical
