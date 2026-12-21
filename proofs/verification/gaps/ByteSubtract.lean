import Interval

namespace Ghost.Borrow
open Opening

/-- Process the suffix from byte 31 toward byte zero, as in the
    evaluator. No incoming borrow at the low end. -/
def suffix (a b : Word) : Nat → Nat
  | 0 => 0
  | k+1 => if a (31-k) < b (31-k) + suffix a b k then 1 else 0

def flags (a b : Word) : Word := fun i => suffix a b (32-i)
def differences (a b : Word) : Word := fun i =>
  a i + 256 * flags a b i - (b i + bIn (flags a b) (i+1))

theorem suffixBit (a b k) : suffix a b k = 0 ∨ suffix a b k = 1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ => rw [suffix]; split <;> simp

theorem asFlag (a b : Word) (i : Nat) (hi : i < 32) :
    flags a b i = if a i < b i + bIn (flags a b) (i+1) then 1 else 0 := by
  have next : bIn (flags a b) (i+1) = suffix a b (31-i) := by
    unfold bIn flags
    split
    · rw [show 32-(i+1) = 31-i by omega]
    · rw [show 31-i = 0 by omega]
      rfl
  rw [next,flags,show 32-i = (31-i)+1 by omega,suffix,show 31-(31-i) = i by omega]

theorem isSmall (a b : Word) (i : Nat) : bIn (flags a b) i ≤ 1 := by
  unfold bIn flags
  have := suffixBit a b (32-i)
  split <;> omega

theorem canonicalBit {n : Nat} (h : n = 0 ∨ n = 1) : n < modulus ∧ bit n := by
  rcases h with rfl|rfl <;> unfold bit <;> decide

variable {a b d c : Word}

theorem fits (ha : Bytes32 a) (hb : Bytes32 b) (i : Nat) (hi : i < 32) :
    differences a b i < 256 ∧
    a i + 256 * flags a b i = b i + bIn (flags a b) (i+1) + differences a b i := by
  have := isSmall a b (i+1)
  have va := ha i hi
  have vb := hb i hi
  rw [differences,asFlag _ _ _ hi]
  split <;> omega

theorem constructed (ha : Bytes32 a) (hb : Bytes32 b) :
    Difference a b (differences a b) (flags a b) := by
  refine ⟨ha,hb,fun i hi => (fits ha hb i hi).1,fun i _ => canonicalBit (suffixBit a b _),?_⟩
  intro i hi
  rw [(fits ha hb i hi).2]

theorem forced (h : Difference a b d c) (i : Nat) (hi : i < 32) :
    c i = (if a i < b i + bIn c (i+1) then 1 else 0) := by
  have eq := plainColumn h i hi
  rw [show bIn c i = c i from if_pos hi] at eq
  have bin := binary (h.bits i hi).1 (h.bits i hi).2
  have width := h.diff i hi
  split <;> omega

theorem uniqueFlag (h : Difference a b d c) (i : Nat) (hi : i < 32) :
    c i = flags a b i := by
  rw [forced h i hi,asFlag _ _ _ hi]
  by_cases less : i+1 < 32
  · rw [bIn,bIn,if_pos less,if_pos less,uniqueFlag h (i+1) less]
  · simp [bIn,less]
termination_by 32-i

theorem uniqueDigit (h : Difference a b d c) (i : Nat) (hi : i < 32) :
    d i = differences a b i := by
  have a1 := plainColumn h i hi
  rw [show bIn c i = c i from if_pos hi,uniqueFlag h i hi] at a1
  have a2 : bIn c (i+1) = bIn (flags a b) (i+1) := by
    unfold bIn
    split
    next yes => exact uniqueFlag h _ yes
    next => rfl
  rw [a2] at a1
  unfold differences
  omega

theorem borrowIff (h : Difference a b d c) :
    c 0 = 1 ↔ amount a < amount b := by
  refine ⟨strictBorrow h,?_⟩
  intro lt
  have total := subtraction h 32 (by decide)
  rw [show bIn c 32 = 0 from rfl] at total
  have bound := h.bits 0 (by decide)
  rcases binary bound.1 bound.2 with no|yes
  · rw [no,Nat.mul_zero] at total
    unfold amount at lt
    omega
  exact yes

end Ghost.Borrow

#print axioms Ghost.Borrow.suffixBit
#print axioms Ghost.Borrow.asFlag
#print axioms Ghost.Borrow.isSmall
#print axioms Ghost.Borrow.canonicalBit
#print axioms Ghost.Borrow.fits
#print axioms Ghost.Borrow.constructed
#print axioms Ghost.Borrow.forced
#print axioms Ghost.Borrow.uniqueFlag
#print axioms Ghost.Borrow.uniqueDigit
#print axioms Ghost.Borrow.borrowIff
