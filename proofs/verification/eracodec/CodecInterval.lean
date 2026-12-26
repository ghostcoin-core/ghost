import CodecLayout

namespace Ghost.EraCodec

-- The start and count are decoded uint64 values. After a successful seek,
-- these are the guards encountered when both fixed-size word reads succeed.
def admitted (bytes : Int) (start count : Nat) :=
  !shortFile bytes && !badCount count && !shortIndex bytes count && !tooHigh start count

theorem exactMetadata (bytes : Int) (start count : Nat) (bounded : start < modulus) :
    admitted bytes start count = true ↔
      0 < count ∧ count ≤ 8192 ∧ 24 + (count : Int) * 8 ≤ bytes ∧ start + count ≤ modulus := by
  simp [admitted, shortFile, badCount, archiveLimit, shortIndex, tooHigh]
  omega

theorem exactMembership (start count n : Nat) :
    contains start count n = true ↔ start ≤ n ∧ n < start + count := by
  simp [contains]
  omega

theorem exactStop (start count n : Nat) :
    exhausted start count n = true ↔ n < start ∨ start + count ≤ n := by
  simp [exhausted, contains]
  omega

-- All index arithmetic uses signed offsets. The count guard also keeps
-- the unsigned intermediate count * 8 representable.
theorem indexBounds (bytes : Int) (start count n : Nat)
    (signed : bytes < 2^63) (bounded : start < modulus)
    (ok : admitted bytes start count = true) (inside : contains start count n = true) :
    count * 8 < 2^63 ∧ (n - start) * 8 < 2^63 ∧
    0 ≤ indexBase bytes count ∧ startWord bytes count = indexBase bytes count + 8 ∧
    startWord bytes count + 8 ≤ indexWord bytes start count n ∧
    indexWord bytes start count n + 8 ≤ bytes - 8 ∧ bytes - 8 < 2^63 := by
  rw [exactMetadata _ _ _ bounded] at ok
  rw [exactMembership] at inside
  unfold indexWord indexBase startWord
  omega

theorem exactRelative (base delta : Int) :
    invalidRelative base delta = false ↔ 0 ≤ base + delta ∧ base + delta + 8 ≤ base := by
  simp [invalidRelative]
  omega

theorem closesOwned (owned ok : Bool) :
    closeOn owned ok = true ↔ owned = true ∧ ok = false := by simp [closeOn]

-- The previous guard computed the exclusive end in uint64.
def wrappedEnd (start count n : Nat) := decide ((start + count) % modulus ≤ n)

theorem ordinaryAgreement (start count n : Nat) (initial : start ≤ n)
    (ordinary : start + count < modulus) :
    wrappedEnd start count n = exhausted start count n := by
  apply Bool.eq_iff_iff.mpr
  rw [exactStop]
  simp [wrappedEnd, Nat.mod_eq_of_lt ordinary]
  omega

theorem lastDifference (start count n : Nat) (last : start + count = modulus)
    (inside : start ≤ n) (bounded : n < modulus) :
    wrappedEnd start count n = true ∧ exhausted start count n = false := by
  have mem := (exactMembership start count n).2 ⟨inside, by omega⟩
  simp [wrappedEnd, last, exhausted, mem]

theorem stopAtEnd (start count : Nat) (limit : count ≤ 8192)
    (fits : start + count ≤ modulus) :
    exhausted start count ((start + count) % modulus) = true := by
  rw [exactStop]
  rcases Nat.lt_or_eq_of_le fits with ordinary | last
  · rw [Nat.mod_eq_of_lt ordinary]
    exact Or.inr (Nat.le_refl _)
  · rw [last, Nat.mod_self]
    left
    unfold modulus at last
    omega

#print axioms exactMetadata
#print axioms exactMembership
#print axioms exactStop
#print axioms indexBounds
#print axioms exactRelative
#print axioms closesOwned
#print axioms ordinaryAgreement
#print axioms lastDifference
#print axioms stopAtEnd

end Ghost.EraCodec
