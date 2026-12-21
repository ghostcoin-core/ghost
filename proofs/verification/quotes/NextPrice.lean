import Match

namespace Ghost.Quote

open Ghost.Bundle

structure Parent where
  limit : Nat
  used : Nat
  base : Nat
  deriving DecidableEq

def target (p : Parent) := p.limit / 2
def delta (p : Parent) := max (p.used - target p) (target p - p.used)
def amount (p : Parent) := p.base * delta p / target p / 8

-- Separate the expressions used by the JS page from the absolute
-- difference in the native reader. Header and width checks are explicit.
def child (p : Parent) :=
  if target p = 0 ∨ p.used = target p then p.base
  else if p.used > target p then
    p.base + max ((p.used-target p)*p.base/target p/8) 1
  else p.base - ((target p-p.used)*p.base/target p/8)

def nextBase (p : Parent) :=
  if p.used > target p then p.base + max (amount p) 1 else p.base - amount p

def safeHeader (p : Parent) :=
  0 < target p ∧ p.used ≤ p.limit ∧ p.base * delta p < 2^128 ∧ nextBase p < 2^128

instance (p : Parent) : Decidable (safeHeader p) := by unfold safeHeader; infer_instance

variable {p : Parent}

theorem neutral (same : p.used = target p) : nextBase p = p.base := by
  simp [nextBase,amount,delta,same]

theorem childAgreement (live : 0 < target p) : child p = nextBase p := by
  by_cases eq : p.used = target p
  · rw [neutral eq,child,if_pos (Or.inr eq)]
  · rw [child,if_neg (by omega),nextBase]
    split
    · have z : target p - p.used = 0 := by omega
      simp [amount,delta,z,Nat.mul_comm]
    · have z : p.used - target p = 0 := by omega
      simp [amount,delta,z,Nat.mul_comm]

theorem falling (live : 0 < target p) (below : p.used ≤ target p) :
    amount p ≤ p.base/8 ∧ nextBase p ≤ p.base ∧ nextBase p + amount p = p.base := by
  have diff : delta p ≤ target p := by unfold delta; omega
  have h := Nat.mul_le_mul_left p.base diff
  have div := Nat.div_le_div_right (c := target p) h
  rw [Nat.mul_div_cancel _ live] at div
  have small : amount p ≤ p.base/8 := Nat.div_le_div_right div
  rw [nextBase,if_neg (by omega)]
  omega

theorem rising (more : target p < p.used) : p.base < nextBase p := by
  rw [nextBase,if_pos more]
  omega

theorem headroom (minTarget : 2500 ≤ target p) (used : p.used ≤ p.limit) :
    nextBase p ≤ price p.base := by
  have diff : delta p ≤ target p + 1 := by
    unfold delta target
    omega
  have h := Nat.mul_le_mul_left p.base diff
  rw [Nat.mul_add,Nat.mul_one] at h
  have q := Nat.div_le_div_right (c := target p) h
  rw [Nat.add_comm (p.base * target p),Nat.add_mul_div_right _ _ (by omega)] at q
  have extra := Nat.div_le_div_left minTarget (by decide : 0 < 2500) (a := p.base)
  have b : amount p ≤ p.base/8 + p.base/20000 + 1 := by
    unfold amount
    omega
  unfold nextBase price
  split <;> omega

theorem nativeRange (floor : 2500 ≤ target p) (bounded : p.limit ≤ 30000000)
    (valid : p.used ≤ p.limit) (base : p.base < 2^96) : safeHeader p := by
  have h := headroom floor valid
  have diff : delta p ≤ 30000000 := by unfold delta target; omega
  have lim := Nat.mul_le_mul (Nat.le_of_lt base) diff
  unfold price at h
  exact ⟨by omega,valid,by omega,by omega⟩

end Ghost.Quote

#print axioms Ghost.Quote.neutral
#print axioms Ghost.Quote.childAgreement
#print axioms Ghost.Quote.falling
#print axioms Ghost.Quote.rising
#print axioms Ghost.Quote.headroom
#print axioms Ghost.Quote.nativeRange
