import ColumnCarry

namespace Ghost.Amounts

def bytes32 (n : Nat) : Word := fun i => n / 256^(31-i) % 256
def atBit (n i : Nat) := n / 2^i % 2

theorem fieldBit {v : Nat} (h : v < 2) : bit v := by
  unfold bit
  rcases (show v = 0 ∨ v = 1 by omega) with e|e <;> rw [e] <;> decide

theorem byteBelow (n i : Nat) : bytes32 n i < 256 := Nat.mod_lt _ (by decide)

theorem bitBelow (n i : Nat) : atBit n i < 2 := Nat.mod_lt _ (by decide)

theorem reconstructByte {n : Nat} (bound : n < 256) : octet (atBit n) = n := by
  unfold octet atBit
  simp only [Nat.reducePow]
  omega

theorem zeros {n i} (bound : n < 2^96) (early : i < 20) : bytes32 n i = 0 := by
  have exp : 12 ≤ 31 - i := by omega
  have big : n < 256^(31-i) :=
    Nat.lt_of_lt_of_le (show n < 256^12 from bound)
      (Nat.pow_le_pow_right (by decide) exp)
  simp [bytes32,Nat.div_eq_of_lt big]

theorem prefixValue {n : Nat} (bound : n < 2^96) (i : Nat) (hi : i ≤ 32) :
    readBE (bytes32 n) i = n / 256^(32-i) := by
  induction i with
  | zero =>
    have small : n < 256^32 := Nat.lt_trans bound (by decide)
    exact (Nat.div_eq_of_lt small).symm
  | succ i ih =>
    rw [readBE,ih (by omega),bytes32,show 32 - (i+1) = 31-i by omega,
      show 32 - i = 31-i+1 by omega,Nat.pow_succ,← Nat.div_div_eq_div_mul]
    omega

theorem exactWord {n} (bound : n < 2^96) : amount (bytes32 n) = n := by
  rw [amount,prefixValue bound _ (by decide)]
  simp

theorem limbExponent (j : Nat) (hj : j < 6) :
    256^(31-(31-2*j)) = 65536^j ∧ 256^(31-(30-2*j)) = 65536^j * 256 := by
  rw [show 31-(31-2*j) = 2*j by omega,show 31-(30-2*j) = 2*j+1 by omega,
    Nat.pow_succ,Nat.pow_mul]
  exact ⟨rfl,rfl⟩

theorem bytePair (n j : Nat) (hj : j < 6) : pair (bytes32 n) j = limb n j := by
  rw [pair,bytes32,bytes32,(limbExponent j hj).1,(limbExponent j hj).2,
    ← Nat.div_div_eq_div_mul,limb,high]
  omega

end Ghost.Amounts

#print axioms Ghost.Amounts.fieldBit
#print axioms Ghost.Amounts.byteBelow
#print axioms Ghost.Amounts.bitBelow
#print axioms Ghost.Amounts.reconstructByte
#print axioms Ghost.Amounts.zeros
#print axioms Ghost.Amounts.prefixValue
#print axioms Ghost.Amounts.exactWord
#print axioms Ghost.Amounts.limbExponent
#print axioms Ghost.Amounts.bytePair
