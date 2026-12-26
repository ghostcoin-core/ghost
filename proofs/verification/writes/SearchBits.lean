import SearchLayout
import PairedPaths

namespace Ghost.Writes.Search

open Ghost.Writes.Paired

-- High n bits of a 32-byte, big-endian key.
def high (x n : Nat) := x >>> (256 - n)
def differing (x y : Nat) := 256 - fork x y

def scan (x y : Nat) (i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => if scanning (turn x i) (turn y i) then scan x y (i+1) n else i

variable {a b d i : Nat}

theorem byteOrder (a i : Nat) (bound : i < 256) :
    turn a i = decide (high a (i+1) % 2 = 1) := by
  unfold turn high
  rw [show (256 : Nat) = 2^8 by decide, Nat.testBit_mod_two_pow]
  have small : 7 - i % 8 < 8 := by omega
  rw [decide_eq_true small, Bool.true_and, Nat.testBit_shiftRight]
  rw [← Nat.testBit_zero, Nat.testBit_shiftRight, Nat.add_zero]
  congr 1
  omega

theorem halve (a i : Nat) (bound : i < 256) :
    high a i = high a (i+1) / 2 := by
  unfold high
  rw [show 256-i = (256-(i+1))+1 by omega, Nat.shiftRight_succ]

theorem shorter (eq : high a d = high b d) (le : i ≤ d) : high a i = high b i := by
  rw [high, high, ←samePosition]
  exact Nat.le_trans ((samePosition a b (256-d)).mpr eq) (by omega)

theorem sameTurn (eq : high a d = high b d) (lt : i < d) (bound : d ≤ 256) :
    turn a i = turn b i := by
  rw [byteOrder a i (by omega), byteOrder b i (by omega), shorter eq lt]

theorem keyOrder (eq : high a d = high b d) (bound : d < 256)
    (left : turn a d = false) (right : turn b d = true) : a < b := by
  rw [halve a d bound, halve b d bound] at eq
  rw [byteOrder a d bound] at left
  rw [byteOrder b d bound] at right
  simp only [decide_eq_false_iff_not, decide_eq_true_eq] at left right
  apply Nat.lt_of_not_ge
  intro smaller
  have hh : high b (d+1) ≤ high a (d+1) := by
    simp only [high, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right (by omega)
  omega

theorem common (ha : a < 2^256) (hb : b < 2^256) :
    high a (differing a b) = high b (differing a b) := by
  have hw := within ha hb
  rw [high, high, ←samePosition, differing]
  omega

theorem diffLength (a b : Nat) : differing a b ≤ 256 := Nat.sub_le _ _

theorem equalBits : differing a b = 256 ↔ a = b := by
  have h := samePosition a b 0
  simp [Nat.shiftRight_zero] at h
  unfold differing
  omega

theorem differentBit (dlt : differing a b < 256) (ha : a < 2^256) (hb : b < 2^256) :
    turn a (differing a b) ≠ turn b (differing a b) := by
  have eq := common ha hb
  rw [halve a _ dlt, halve b _ dlt] at eq
  rw [byteOrder a _ dlt, byteOrder b _ dlt]
  intro same
  have longer : high a (differing a b + 1) = high b (differing a b + 1) := by
    simp only [decide_eq_decide] at same
    omega
  rw [high, high, ←samePosition] at longer
  unfold differing at *
  have hw := within ha hb
  omega

theorem firstDifference (ha : a < 2^256) (hb : b < 2^256) :
    scan a b 0 width = differing a b := by
  suffices H : ∀ n i, i + n = 256 → i ≤ differing a b → scan a b i n = differing a b from
    H width 0 rfl (Nat.zero_le _)
  intro n
  induction n with
  | zero =>
    intro i total _
    rw [scan]
    have := diffLength a b
    omega
  | succ n ih =>
    intro i total bound
    by_cases earlier : i < differing a b
    · have eq := sameTurn (common ha hb) earlier (diffLength a b)
      rw [scan, scanning, eq, beq_self_eq_true, if_pos rfl]
      exact ih _ (by omega) earlier
    · have endAt : i = differing a b := by omega
      subst i
      have ne := differentBit (by omega) ha hb
      simp [scan, scanning, ne]

#print axioms byteOrder
#print axioms halve
#print axioms shorter
#print axioms sameTurn
#print axioms keyOrder
#print axioms common
#print axioms diffLength
#print axioms equalBits
#print axioms differentBit
#print axioms firstDifference

end Ghost.Writes.Search
