import Membership

/- The data holder's private marker is compared with the two neighbors
   in the authenticated marker tree. Lift both 32-byte subtraction chains
   from the evaluator field to natural numbers. -/
namespace Ghost.Opening

def bIn (borrow : Word) (i : Nat) : Nat := if i < 32 then borrow i else 0

structure Difference (a b d borrow : Word) : Prop where
  left : Bytes32 a
  right : Bytes32 b
  diff : Bytes32 d
  bits : ∀ i < 32, borrow i < modulus ∧ bit (borrow i)
  column : ∀ i < 32, (a i + 256 * borrow i) % modulus =
    (b i + bIn borrow (i+1) + d i) % modulus

theorem byteBound {w : Word} (ok : Bytes32 w) (n : Nat) (hn : n ≤ 32) :
    readBE w n < 256^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    have previous := ih (by omega)
    have byte := ok i hn
    rw [readBE, Nat.pow_succ]
    omega

theorem plainColumn {a b d c} (h : Difference a b d c) (i : Nat) (hi : i < 32) :
    a i + 256 * bIn c i = b i + bIn c (i+1) + d i := by
  have aa := h.left i hi
  have bb := h.right i hi
  have dd := h.diff i hi
  have carry := binary (h.bits i hi).1 (h.bits i hi).2
  have input : bIn c (i+1) ≤ 1 := by
    unfold bIn
    split
    next lo =>
      have bits := binary (h.bits _ lo).1 (h.bits _ lo).2
      omega
    · decide
  have row := h.column i hi
  rw [show bIn c i = c i from if_pos hi]
  rw [Nat.mod_eq_of_lt (show a i + 256 * c i < modulus by unfold modulus; omega),
      Nat.mod_eq_of_lt (show b i + bIn c (i+1) + d i < modulus by unfold modulus; omega)] at row
  exact row

theorem subtraction {a b d c} (h : Difference a b d c) (n : Nat) (hn : n ≤ 32) :
    readBE a n + 256^n * c 0 = readBE b n + readBE d n + bIn c n := by
  induction n with
  | zero => simp [bIn, readBE]
  | succ i ih =>
    have carry := ih (by omega)
    have digit := plainColumn h i hn
    rw [readBE, readBE, readBE, Nat.pow_succ, Nat.mul_right_comm]
    omega

theorem strictBorrow {a b d c} (h : Difference a b d c) (out : c 0 = 1) :
    amount a < amount b := by
  have total := subtraction h 32 (Nat.le_refl _)
  have small := byteBound h.diff 32 (Nat.le_refl _)
  rw [out, Nat.mul_one, show bIn c 32 = 0 by rfl] at total
  unfold amount
  omega

def byteSum (w : Word) : Nat → Nat
  | 0 => 0
  | i+1 => byteSum w i + w i

theorem zeroSum {w : Word} (ok : Bytes32 w) (hz : byteSum w 32 % modulus = 0) :
    amount w = 0 := by
  have small (n : Nat) (hn : n ≤ 32) : byteSum w n ≤ 255*n := by
    induction n with
    | zero => exact (Nat.le_refl _)
    | succ i ih =>
      have bound := ih (by omega)
      have byte := ok i hn
      rw [byteSum]
      omega
  have lt : byteSum w 32 < modulus := by
    have b := small 32 (Nat.le_refl _)
    unfold modulus
    omega
  rw [Nat.mod_eq_of_lt lt] at hz
  have z (n : Nat) (h : byteSum w n = 0) : readBE w n = 0 := by
    induction n with
    | zero => rfl
    | succ i ih =>
      rw [byteSum] at h
      rw [readBE, ih (by omega)]
      omega
  exact z 32 hz

def Gap (low m high : Nat) := low < m ∧ (m < high ∨ high = 0)

theorem between {a m b d e x y z}
    (low : Difference a m d x) (high : Difference m b e y)
    (first : x 0 % modulus = 1)
    (flag : z < modulus ∧ bit z)
    (sum : (z * byteSum b 32) % modulus = 0)
    (last : ((1 + modulus - z) * (1 + modulus - y 0)) % modulus = 0) :
    Gap (amount a) (amount m) (amount b) := by
  have l := low.bits 0 (by decide)
  rw [Nat.mod_eq_of_lt l.1] at first
  refine ⟨strictBorrow low first, ?_⟩
  rcases binary flag.1 flag.2 with hz | hz
  · left
    apply strictBorrow high
    have bit0 := high.bits 0 (by decide)
    rcases binary bit0.1 bit0.2 with h | h
    · rw [hz,h] at last
      exact False.elim ((by decide : ((1+modulus-0)*(1+modulus-0)) % modulus ≠ 0) last)
    · exact h
  · rw [hz, Nat.one_mul] at sum
    exact Or.inr (zeroSum high.right sum)

end Ghost.Opening
#print axioms Ghost.Opening.byteBound
#print axioms Ghost.Opening.plainColumn
#print axioms Ghost.Opening.subtraction
#print axioms Ghost.Opening.strictBorrow
#print axioms Ghost.Opening.zeroSum
#print axioms Ghost.Opening.between
