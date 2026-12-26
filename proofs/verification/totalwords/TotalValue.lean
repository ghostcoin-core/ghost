import TotalLimb

namespace Ghost.TotalWords

/-- Four little-endian limbs in memory. The storage bytes run in reverse
    limb order and in big-endian order within each limb. -/
structure Counter where
  a : Limb
  b : Limb
  c : Limb
  d : Limb
  deriving DecidableEq, Repr

def value (x : Counter) : Nat :=
  x.a.val + radix * (x.b.val + radix * (x.c.val + radix * x.d.val))

def words (n : Nat) : Counter :=
  ⟨limb n, limb (n/radix), limb (n/radix/radix), limb (n/radix/radix/radix)⟩

theorem valueLt (x : Counter) : value x < limit := by
  have r : radix = 18446744073709551616 := rfl
  simp only [value, limit, radix]
  omega

theorem valueWords (n : Nat) : value (words n) = n % limit := by
  simp only [value, words, limb, radix, limit]
  omega

theorem fitsWords {n : Nat} (h : n < limit) : value (words n) = n := by
  exact (valueWords n).trans (Nat.mod_eq_of_lt h)

theorem sameValue {x y : Counter} (h : value x = value y) : x = y := by
  cases x with
  | mk a b c d =>
    cases y with
    | mk e f g i =>
      simp only [value, radix] at h
      have r : radix = 18446744073709551616 := rfl
      congr 1 <;> apply Fin.ext <;> omega

theorem wordsValue (x : Counter) : words (value x) = x :=
  sameValue (fitsWords (valueLt x))

theorem zeroValue : value (words 0) = 0 := rfl

theorem largest : value (words (limit-1)) = limit-1 := rfl

theorem truncation (n : Nat) : words (n + limit) = words n := by
  apply sameValue
  rw [valueWords, valueWords, Nat.add_mod_right]

#print axioms valueLt
#print axioms valueWords
#print axioms fitsWords
#print axioms sameValue
#print axioms wordsValue
#print axioms zeroValue
#print axioms largest
#print axioms truncation

end Ghost.TotalWords
