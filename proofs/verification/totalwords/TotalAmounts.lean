import TotalEscrow

namespace Ghost.TotalWords

def octets (x : Octets) : List Nat :=
  [x.b0.val, x.b1.val, x.b2.val, x.b3.val, x.b4.val, x.b5.val, x.b6.val, x.b7.val]

def bytes (x : StorageWord) : List Nat :=
  octets x.first ++ octets x.second ++ octets x.third ++ octets x.fourth

def highZero (x : StorageWord) (width : Nat) : Bool :=
  ((bytes x).take width).all (· == 0)

theorem storageLength (x : StorageWord) : (bytes x).length = 32 := by
  simp [bytes, octets]

theorem fullHigh (x : Octets) : (octets x).all (· == 0) = true ↔ unpack x = 0 := by
  simp [octets, unpack]
  omega

theorem halfHigh (x : Octets) :
    ((octets x).take 4).all (· == 0) = true ↔ unpack x < 2^32 := by
  simp [octets, unpack]
  omega

theorem highParts (x : StorageWord) :
    highZero x 20 = true ↔
      unpack x.first = 0 ∧ unpack x.second = 0 ∧ unpack x.third < 2^32 := by
  rw [← fullHigh, ← fullHigh, ← halfHigh]
  simp [highZero, bytes, octets, and_assoc]

theorem highExact (x : StorageWord) : highZero x 20 = true ↔ bigValue x < 2^96 := by
  rw [highParts]
  have low := octetsFit x.fourth
  simp only [bigValue, radix] at *
  omega

theorem decodedHigh (x : Counter) : highZero (bytes32 x) 20 = true ↔ value x < 2^96 := by
  rw [highExact, writeValue]

theorem amountRoom (a f : Counter) (outWidth : value a < 2^96) (feeWidth : value f < 2^96) :
    value a + value f < limit := by
  unfold limit
  omega

#print axioms storageLength
#print axioms fullHigh
#print axioms halfHigh
#print axioms highParts
#print axioms highExact
#print axioms decodedHigh
#print axioms amountRoom

end Ghost.TotalWords
