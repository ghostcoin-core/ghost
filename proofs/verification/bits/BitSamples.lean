import BitJoin

namespace Ghost.Bits

def sample (k : Nat) : Row := fun i =>
  if i = 63 then 1 else if 32 ≤ i ∧ i < 32+k then 1 else 0

theorem topBit : encode (modulus - 1) 30 = 1 ∧ encode (modulus - 1) 31 = 1 := by decide

theorem boundary : reconstruction (encode (modulus - 1)) = modulus - 1 ∧
    partialValue (encode (modulus - 1)) 27 = 0 ∧
    partialValue (encode (modulus - 2)) 27 = 134217727 := by decide

theorem firstPast : guardValue (encode modulus) % modulus = 1 := by decide

theorem singleWire : live (sample 1) 1 := by
  refine ⟨rfl,by decide,?_⟩
  intro i pos
  simp [sample,show 32 + i ≠ 63 by omega, show 32 + i < 33 ↔ i = 0 by omega]

theorem exampleJoin : join (encode 3) 0 1 = 1 ∧ join (encode 3) 0 2 = 3 ∧
    join (encode (modulus - 1)) 0 31 = modulus - 1 := by decide

theorem omitted : output (sample 1) (encode 3) 1 = none :=
  disabled singleWire _ (by decide) (by decide)

end Ghost.Bits

#print axioms Ghost.Bits.topBit
#print axioms Ghost.Bits.boundary
#print axioms Ghost.Bits.firstPast
#print axioms Ghost.Bits.singleWire
#print axioms Ghost.Bits.exampleJoin
#print axioms Ghost.Bits.omitted
