import Std
import FieldLaw

namespace Ghost.Hint

abbrev Row := Nat → Int

def packed (r : Row) (start : Nat) : Nat → Int
  | 0 => 0
  | k+1 => packed r start k + r (start+k) * 2^k

def lane (r : Row) (j : Nat) : Row := fun i => r (82*j+i)

def inField (x : Int) := 0 ≤ x ∧ x < modulus
def isBit (x : Int) := x = 0 ∨ x = 1

structure Values where
  high : Int
  room : Int
  last : Int
  inv : Int
  shifted : Int
  slack : Int
  pos : Int
  distance : Int
  hint : Int
  wrap : Int
  result : Int
  remaining : Int

theorem fieldProduct {a b : Int} (h : a * b % (modulus : Int) = 0) :
    a % (modulus : Int) = 0 ∨ b % (modulus : Int) = 0 := by
  have left := Int.emod_nonneg a (by decide : (modulus : Int) ≠ 0)
  have right := Int.emod_nonneg b (by decide : (modulus : Int) ≠ 0)
  have eq : ((a % modulus).toNat * (b % modulus).toNat) % modulus = 0 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg left, Int.toNat_of_nonneg right,
      Int.mul_emod, Int.emod_emod, Int.emod_emod, ← Int.mul_emod, h]
    rfl
  have sep := Ghost.zeroProduct eq
  unfold modulus at *
  omega

theorem bitRange {x : Int} (fit : inField x) (valid : x*(x-1) % (modulus : Int) = 0) :
    isBit x := by
  have zero := fieldProduct valid
  unfold inField at fit
  unfold isBit
  unfold modulus at *
  omega

theorem wrapRange {x : Int} (fit : inField x)
    (valid : x*(x-1)*(x+1) % (modulus : Int) = 0) :
    x = 0 ∨ x = 1 ∨ x = (modulus : Int) - 1 := by
  rcases fieldProduct valid with a|b
  · have := bitRange fit a
    unfold isBit at this
    omega
  · unfold inField at fit
    unfold modulus at *
    omega

theorem width {r : Row} {k start : Nat} (bits : ∀ j < k, isBit (r (start+j))) :
    0 ≤ packed r start k ∧ packed r start k < 2^k := by
  induction k with
  | zero => simp [packed]
  | succ k ih =>
    have prev := ih (fun j lt => bits j (by omega))
    rw [packed,Int.pow_succ]
    rcases bits k (by omega) with b|b
    · rw [b,Int.zero_mul]; omega
    · rw [b,Int.one_mul]; omega

end Ghost.Hint

#print axioms Ghost.Hint.fieldProduct
#print axioms Ghost.Hint.bitRange
#print axioms Ghost.Hint.wrapRange
#print axioms Ghost.Hint.width
