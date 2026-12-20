/- Closed arithmetic for the field order of the ordinary coin evaluator.
   No external library, native reduction or unchecked arithmetic oracle. -/
namespace Ghost
def modulus : Nat := 2013265921

private def interval (start : Nat) : Nat → Bool
  | 0 => decide (modulus % start ≠ 0)
  | n+1 => interval start n && interval (start + 2^n) n

-- Separate intervals keep kernel memory bounded. 45058^2 exceeds the
-- modulus, so a product of two smaller proper factors cannot escape them.
private theorem rangeA : interval 2 14 = true := by decide +kernel
private theorem rangeB : interval 16386 14 = true := by decide +kernel
private theorem rangeC : interval 32770 13 = true := by decide +kernel
private theorem rangeD : interval 40962 12 = true := by decide +kernel

private theorem interval_spec {n start d : Nat} (h : interval start n = true)
    (lo : start ≤ d) (hi : d < start + 2^n) : modulus % d ≠ 0 := by
  induction n generalizing start with
  | zero =>
    simp only [Nat.pow_zero] at hi
    have eq : start = d := by omega
    simpa [interval, eq] using h
  | succ n ih =>
    simp only [interval, Bool.and_eq_true] at h
    rw [Nat.pow_succ] at hi
    by_cases mid : d < start + 2^n
    · exact ih h.left lo mid
    · exact ih h.right (by omega) (by omega)

private theorem divisor {d : Nat} (h : d ∣ modulus) : d = 1 ∨ d = modulus := by
  have large : ∀ a, a ∣ modulus → 2 ≤ a → 45058 ≤ a := by
    intro a ha two
    have hz := Nat.mod_eq_zero_of_dvd ha
    by_cases a1 : a < 16386
    · exact False.elim (interval_spec rangeA two a1 hz)
    by_cases a2 : a < 32770
    · exact False.elim (interval_spec rangeB (by omega) a2 hz)
    by_cases a3 : a < 40962
    · exact False.elim (interval_spec rangeC (by omega) a3 hz)
    by_cases a4 : a < 45058
    · exact False.elim (interval_spec rangeD (by omega) a4 hz)
    · omega
  obtain ⟨e, he⟩ := h
  by_cases hd : d = 1
  · exact Or.inl hd
  by_cases he1 : e = 1
  · rw [he1, Nat.mul_one] at he
    exact Or.inr he.symm
  have pos := Nat.pos_of_mul_pos_left (show 0 < d * e from he ▸ (by decide : 0 < modulus))
  have pos' := Nat.pos_of_mul_pos_right (show 0 < d * e from he ▸ (by decide : 0 < modulus))
  have hlarge := Nat.mul_le_mul (large d ⟨e, he⟩ (by omega))
    (large e ⟨d, he.trans (Nat.mul_comm d e)⟩ (by omega))
  rw [← he] at hlarge
  unfold modulus at hlarge
  omega

theorem zeroProduct {a b : Nat} (h : (a * b) % modulus = 0) :
    a % modulus = 0 ∨ b % modulus = 0 := by
  have hh : modulus ∣ Nat.gcd modulus a * b :=
    Nat.dvd_gcd_mul_iff_dvd_mul.mpr (Nat.dvd_of_mod_eq_zero h)
  rcases divisor (Nat.gcd_dvd_left modulus a) with eq | eq
  · rw [eq, Nat.one_mul] at hh
    exact Or.inr (Nat.mod_eq_zero_of_dvd hh)
  · have dv := Nat.gcd_dvd_right modulus a
    rw [eq] at dv
    exact Or.inl (Nat.mod_eq_zero_of_dvd dv)

end Ghost
