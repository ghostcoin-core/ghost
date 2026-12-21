import CanonicalBits

namespace Ghost.Bits

def digit (n i : Nat) := n / 2^i % 2

theorem digitBound (n i : Nat) : digit n i = 0 ∨ digit n i = 1 := by
  unfold digit
  omega

theorem shiftMask (n i : Nat) : (n >>> i) &&& 1 = digit n i := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 1

variable {v : Row} {i k n : Nat}

theorem nextMod (n i : Nat) :
    n % 2^(i+1) = n % 2^i + digit n i * 2^i := by
  rw [Nat.pow_succ,Nat.mod_mul,Nat.mul_comm (2^i)]
  rfl

theorem lowPart (bits : binary v) (count : k ≤ 31) (included : i ≤ k) :
    partialValue v k % 2^i = partialValue v i := by
  induction k with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    by_cases full : i = k+1
    · subst i
      exact Nat.mod_eq_of_lt (prefixBound bits count)
    · have le : i ≤ k := by omega
      have pow : 2^k = 2^(k-i) * 2^i := by rw [← Nat.pow_add,Nat.sub_add_cancel le]
      rw [step,pow,← Nat.mul_assoc,Nat.add_mul_mod_self_right,ih (by omega) le]

theorem wiredLow (bits : binary v) (count : k ≤ 31) :
    reconstruction v % 2^k = partialValue v k := by
  rw [(translated v).1,lowPart bits (Nat.le_refl _) count]

theorem readBit (bits : binary v) (pos : i < 31) : v i = digit (reconstruction v) i := by
  have eq := nextMod (reconstruction v) i
  rw [wiredLow bits pos,wiredLow bits (Nat.le_of_lt pos),step] at eq
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (Nat.add_left_cancel eq)

theorem fromBits (same : ∀ i < k, v i = digit n i) :
    partialValue v k = n % 2^k := by
  induction k with
  | zero => simp [partialValue,Nat.mod_one]
  | succ k ih =>
    rw [step,nextMod,same k (by omega),ih (fun i lt => same i (by omega))]

end Ghost.Bits

#print axioms Ghost.Bits.digitBound
#print axioms Ghost.Bits.shiftMask
#print axioms Ghost.Bits.nextMod
#print axioms Ghost.Bits.lowPart
#print axioms Ghost.Bits.wiredLow
#print axioms Ghost.Bits.readBit
#print axioms Ghost.Bits.fromBits
