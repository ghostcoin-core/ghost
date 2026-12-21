import Std
import BitEquations

namespace Ghost.Bits

abbrev Row := Nat → Nat
def binary (v : Row) := ∀ i < 31, v i = 0 ∨ v i = 1
def bounded (v : Row) := ∀ i < 32, v i < modulus

def partialValue (v : Row) : Nat → Nat
  | 0 => 0
  | 1 => v 0
  | k+2 => partialValue v (k+1) + v (k+1) * 2^(k+1)

theorem step (v : Row) (k : Nat) :
    partialValue v (k+1) = partialValue v k + v k * 2^k := by
  cases k with
  | zero => simp [partialValue]
  | succ => rfl

theorem translated (v : Row) :
    reconstruction v = partialValue v 31 ∧
    guardValue v = v 31 * v 30 * partialValue v 27 ∧
    product v = v 27 * v 28 * v 29 := by
  exact ⟨rfl,rfl,rfl⟩

variable {v : Row} {n : Nat}

theorem bitExact {x : Nat} (field : x < modulus) :
    (x * (x + modulus - 1)) % modulus = 0 ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro ok
    have pair := Ghost.zeroProduct ok
    unfold modulus at field pair
    omega
  · rintro (rfl|rfl) <;> decide

theorem binaryRows (fit : bounded v) (ok : assertions v) : binary v :=
  fun i small => (bitExact (fit i (by omega))).mp (ok.1 i small)

theorem prefixBound (bits : binary v) (size : n ≤ 31) :
    partialValue v n < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    have prev := ih (by omega)
    rw [step,Nat.two_pow_succ]
    rcases bits k size with h|h
    · rw [h,Nat.zero_mul]; omega
    · rw [h,Nat.one_mul]; omega

theorem helperRange (bits : binary v) : product v = 0 ∨ product v = 1 := by
  unfold product
  rcases bits 27 (by decide) with a|a <;>
    rcases bits 28 (by decide) with b|b <;>
      rcases bits 29 (by decide) with c|c <;> simp [a,b,c]

theorem helper (fit : bounded v) (ok : assertions v) : v 31 = product v := by
  have tiny := helperRange (binaryRows fit ok)
  have small : product v < modulus := by unfold modulus; omega
  simpa [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (fit 31 (by decide))] using ok.2.1

end Ghost.Bits

#print axioms Ghost.Bits.step
#print axioms Ghost.Bits.translated
#print axioms Ghost.Bits.bitExact
#print axioms Ghost.Bits.binaryRows
#print axioms Ghost.Bits.prefixBound
#print axioms Ghost.Bits.helperRange
#print axioms Ghost.Bits.helper
