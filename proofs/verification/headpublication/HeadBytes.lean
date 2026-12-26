import HeadLayout

namespace Ghost.HeadPublication

theorem fixedWidth (width n : Nat) : (fixed width n).length = width := by
  induction width generalizing n with
  | zero => rfl
  | succ w ih => simp [fixed, ih]

theorem roundTrip (width n : Nat) (bound : n < 256^width) : unpack (fixed width n) = n := by
  induction width generalizing n with
  | zero =>
    have : n = 0 := by simpa using bound
    subst n
    rfl
  | succ w ih =>
    have small : n / 256 < 256^w :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [Nat.pow_succ] using bound)
    rw [fixed]
    change unpack (_ ++ _) = _
    simp only [unpack, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change unpack (fixed w (n / 256)) * 256 + n % 256 = n
    rw [ih _ small, Nat.mul_comm]
    exact Nat.div_add_mod n 256

theorem fixedUnique {w a b : Nat} (ha : a < 256^w) (hb : b < 256^w)
    (same : fixed w a = fixed w b) : a = b := by
  have e := congrArg unpack same
  rwa [roundTrip _ _ ha, roundTrip _ _ hb] at e

theorem trim (xs : Bytes) :
    let ys := xs.dropWhile (· == 0)
    unpack ys = unpack xs ∧ ys.length ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl, Nat.le_refl 0⟩
  | cons x xs ih =>
    by_cases h : x = 0
    · subst x
      simp only [List.dropWhile, BEq.rfl, List.length_cons]
      exact ⟨ih.1, Nat.le.step ih.2⟩
    · have nonzero : (x == 0) = false := by simpa using h
      simp [List.dropWhile, nonzero]

theorem minimalWord (n : Nat) (bound : n < 256^8) :
    unpack (minimal n) = n ∧ (minimal n).length ≤ 8 := by
  have t := trim (fixed 8 n)
  exact ⟨t.1.trans (roundTrip _ _ bound), by simpa only [fixedWidth, minimal] using t.2⟩

theorem minimumNonempty (n : Nat) (bound : n < 256^8) :
    minimal n = [] ↔ n = 0 := by
  constructor
  · intro h
    have e := (minimalWord n bound).1
    rw [h] at e
    exact e.symm
  · rintro rfl
    rfl

theorem decodeHash (h : Nat) (bound : h < 256^32) : hashOf (fixed 32 h) = h := by
  rw [hashOf, roundTrip _ _ bound, Nat.mod_eq_of_lt bound]

theorem wireUnique (a b : Key) (ha : inRange a) (hb : inRange b)
    (same : wire a = wire b) : a = b := by
  cases a <;> cases b <;> simp [wire] at same ⊢
  · exact fixedUnique ha hb same
  · exact fixedUnique ha hb same

theorem distinctRootRows (k : Key) (kind h : Nat) :
    wire k ≠ rootPrefix ++ [kind] ++ fixed 32 h := by
  cases k <;> simp [wire, rootPrefix]

#print axioms fixedWidth
#print axioms roundTrip
#print axioms fixedUnique
#print axioms trim
#print axioms minimalWord
#print axioms minimumNonempty
#print axioms decodeHash
#print axioms wireUnique
#print axioms distinctRootRows

end Ghost.HeadPublication
