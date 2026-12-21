import Recipe

namespace Ghost.Emission

def scaled (p : Profile) (r : Nat) := r * factor / period p

def dropAt (x k value : Nat) := (x * value / one) / k

/-- The outside subtraction is the last loop iteration, at k = 1.
The innermost subtraction is the first one, at k = 24. -/
def horner (x k : Nat) : Nat → Nat
  | 0 => one
  | n+1 => one - dropAt x k (horner x (k+1) n)

def frac (p : Profile) (r : Nat) := horner (scaled p r) 1 terms
def decayed (p : Profile) (q r : Nat) :=
  initial p * frac p r / 2^(128 + min q shiftMax)
def payout (p : Profile) (e : Nat) :=
  max (decayed p (e / period p) (e % period p)) (floorReward p)
def reward (p : Profile) (height : Nat) :=
  if height = 0 then 0 else payout p (height - 1)

def issued (p : Profile) : Nat → Nat
  | 0 => 0
  | n+1 => issued p n + payout p n

theorem profiles (p : Profile) :
    0 < period p ∧ period p ≤ 2102400 ∧ 4 * period p ≤ factor ∧
    0 < floorReward p ∧ floorReward p ≤ initial p ∧ initial p < 2^64 :=
  by cases p <;> decide

theorem constants : 0 < one ∧ factor < one ∧ 4 * factor < 3 * one ∧
    2^64 < one ∧ one * one = 2^256 := by decide

theorem usable {p : Profile} {r : Nat} (part : r < period p) :
    scaled p r < factor := by
  rw [scaled, Nat.div_lt_iff_lt_mul (profiles p).1, Nat.mul_comm factor]
  have pos : 0 < factor := by decide
  exact Nat.mul_lt_mul_of_pos_right part pos

theorem separated {p : Profile} {a b : Nat} (lt : a < b) :
    scaled p a + 4 ≤ scaled p b := by
  have h := (profiles p).1
  have first : scaled p a * period p ≤ a * factor :=
    (Nat.le_div_iff_mul_le h).mp (Nat.le_refl _)
  have step := Nat.mul_le_mul_right factor (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at step
  unfold scaled
  rw [Nat.le_div_iff_mul_le h, Nat.add_mul]
  exact Nat.le_trans (Nat.add_le_add first (profiles p).2.2.1) step

end Ghost.Emission

#print axioms Ghost.Emission.profiles
#print axioms Ghost.Emission.constants
#print axioms Ghost.Emission.usable
#print axioms Ghost.Emission.separated
