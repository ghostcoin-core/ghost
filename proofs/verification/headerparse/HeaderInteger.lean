import ExtractedHeader

namespace Ghost.HeaderParse

theorem shiftOr (a : Nat) (d : UInt8) :
    (a <<< 8 ||| d.toNat) = a * 256 + d.toNat := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt d.toNat_lt, Nat.shiftLeft_eq]

theorem digits_eq (xs : Bytes) (a : Nat) :
    digits xs a = a * 256 ^ xs.length + integer xs := by
  induction xs generalizing a with
  | nil => simp [digits, integer]
  | cons d ds ih =>
    change digits ds (a * 256 + d.toNat) = _ + digits ds (0 * 256 + d.toNat)
    rw [ih, ih (0 * 256 + d.toNat), List.length_cons, Nat.pow_succ']
    simp [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem integer_cons (d : UInt8) (ds : Bytes) :
    integer (d :: ds) = d.toNat * 256 ^ ds.length + integer ds := by
  change digits ds (0 * 256 + d.toNat) = _
  simp [digits_eq]

theorem integer_bound (xs : Bytes) : integer xs < 256 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons d ds ih =>
    have hb : d.toNat + 1 ≤ 256 := d.toNat_lt
    have h := Nat.mul_le_mul_right (256 ^ ds.length) hb
    rw [Nat.add_mul, Nat.one_mul] at h
    rw [integer_cons, List.length_cons, Nat.pow_succ']
    omega

theorem integer_width {xs : Bytes} {width : Nat} (h : xs.length ≤ width) :
    integer xs < 256 ^ width :=
  Nat.lt_of_lt_of_le (integer_bound xs) (Nat.pow_le_pow_right (by decide) h)

-- Each prefix of a bounded value fits the same machine width.
theorem fold_fits {before after : Bytes} {d : UInt8} {width : Nat}
    (h : (before ++ d :: after).length ≤ width) :
    (integer before <<< 8 ||| d.toNat) < 256 ^ width := by
  have e : integer (before ++ [d]) = integer before * 256 + d.toNat := by
    simp [integer, digits, List.foldl_append]
  rw [shiftOr, ← e]
  apply integer_width
  simp at h ⊢
  omega

theorem length_fits {xs : Bytes} (h : xs.length ≤ 4) : integer xs < 2 ^ 32 :=
  integer_width h

theorem link_fits {xs : Bytes} (h : xs.length ≤ 8) : integer xs < 2 ^ 64 :=
  integer_width h

def Minimal (xs : Bytes) := xs.head? ≠ some 0

theorem minimal_lower {x : UInt8} {xs : Bytes} (h : Minimal (x :: xs)) :
    256 ^ xs.length ≤ integer (x :: xs) := by
  have hn : x.toNat ≠ 0 := by
    intro z
    exact h (congrArg some (UInt8.toNat_inj.mp z))
  rw [integer_cons]
  have ha := Nat.mul_le_mul_right (256 ^ xs.length) (show 1 ≤ x.toNat by omega)
  rw [Nat.one_mul] at ha
  omega

theorem minimal_zero {xs : Bytes} (h : Minimal xs) : integer xs = 0 ↔ xs = [] := by
  cases xs with
  | nil => decide
  | cons x rest =>
    have k := minimal_lower h
    have ht : 0 < 256 ^ rest.length := Nat.pow_pos (by decide)
    simp [show integer (x :: rest) ≠ 0 by omega]

theorem minimal_length {xs ys : Bytes} (h : Minimal xs) (le : integer xs ≤ integer ys) :
    xs.length ≤ ys.length := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x rest =>
    by_cases a : ys.length ≤ rest.length
    · have b := integer_width a
      have c := minimal_lower h
      omega
    · simp; omega

theorem integer_head (x : UInt8) (xs : Bytes) :
    integer (x :: xs) / 256 ^ xs.length = x.toNat := by
  rw [integer_cons, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (integer_bound xs), Nat.zero_add]

theorem integer_injective {xs ys : Bytes} (width : xs.length = ys.length)
    (eq : integer xs = integer ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using width.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at width
    | cons y ys =>
      simp at width
      have d : x = y := by
        apply UInt8.toNat_inj.mp
        rw [← integer_head x xs, ← integer_head y ys, eq, width]
      subst y
      rw [integer_cons, integer_cons, width] at eq
      rw [ih width (Nat.add_left_cancel eq)]

theorem canonical_integer_unique {xs ys : Bytes} (hx : Minimal xs) (hy : Minimal ys)
    (eq : integer xs = integer ys) : xs = ys :=
  integer_injective (Nat.le_antisymm (minimal_length hx (Nat.le_of_eq eq)) (minimal_length hy (Nat.le_of_eq eq.symm))) eq

theorem zero_padded (n : Nat) (xs : Bytes) :
    integer (List.replicate n 0 ++ xs) = integer xs := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, integer_cons, ih]

#print axioms shiftOr
#print axioms digits_eq
#print axioms integer_cons
#print axioms integer_bound
#print axioms integer_width
#print axioms fold_fits
#print axioms length_fits
#print axioms link_fits
#print axioms minimal_lower
#print axioms minimal_zero
#print axioms minimal_length
#print axioms integer_head
#print axioms integer_injective
#print axioms canonical_integer_unique
#print axioms zero_padded

end Ghost.HeaderParse
