namespace Ghost.Security

/-- Exact non-negative rational advantage `num / den` with `0 < den`.
    All concrete-security calculus operates over exact `Nat` ratios with
    zero floating-point arithmetic. -/
structure Adv where
  num : Nat
  den : Nat
  pos : 0 < den
deriving Repr

namespace Adv

/-- Zero advantage `0 / 1`. -/
def zero : Adv := ⟨0, 1, by omega⟩

/-- Unit advantage `1 / 1`. -/
def one : Adv := ⟨1, 1, by omega⟩

/-- Ideal coin-flip probability `1 / 2`. -/
def half : Adv := ⟨1, 2, by omega⟩

/-- Embed a natural number `n` as `n / 1`. -/
def ofNat (n : Nat) : Adv := ⟨n, 1, by omega⟩

/-- Construct an exact rational `n / d` given `0 < d`. -/
def ofFrac (n d : Nat) (h : 0 < d) : Adv := ⟨n, d, h⟩

/-- Exact inverse power of two `1 / 2^bits`. -/
def pow2Inv (bits : Nat) : Adv := ⟨1, 2 ^ bits, Nat.two_pow_pos bits⟩

/-- Exact birthday collision bound `q * (q - 1) / (2 * 2^bits)`.
    For `q = 0` or `q = 1`, the numerator is `0`. -/
def birthday (q bits : Nat) : Adv :=
  ⟨q * (q - 1), 2 * 2 ^ bits, Nat.mul_pos (by omega) (Nat.two_pow_pos bits)⟩

/-- Exact rational equality `a.num / a.den = b.num / b.den`. -/
def eqv (a b : Adv) : Prop := a.num * b.den = b.num * a.den

/-- Exact rational order `a.num / a.den ≤ b.num / b.den`. -/
def le (a b : Adv) : Prop := a.num * b.den ≤ b.num * a.den

/-- Exact strict rational order `a.num / a.den < b.num / b.den`. -/
def lt (a b : Adv) : Prop := a.num * b.den < b.num * a.den

instance : LE Adv := ⟨Adv.le⟩
instance : LT Adv := ⟨Adv.lt⟩

instance (a b : Adv) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

instance (a b : Adv) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

instance (a b : Adv) : Decidable (Adv.eqv a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

/-- Exact addition of non-negative rationals. -/
def add (a b : Adv) : Adv :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.pos b.pos⟩

/-- Exact multiplication of non-negative rationals. -/
def mul (a b : Adv) : Adv :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.pos b.pos⟩

/-- Exact scaling by a natural query or step count `q`. -/
def scale (q : Nat) (a : Adv) : Adv :=
  ⟨q * a.num, a.den, a.pos⟩

instance : HAdd Adv Adv Adv := ⟨Adv.add⟩
instance : HMul Adv Adv Adv := ⟨Adv.mul⟩
instance : HMul Nat Adv Adv := ⟨Adv.scale⟩

/-- Natural-number absolute difference `|x - y|`. -/
def natDist (x y : Nat) : Nat :=
  if y ≤ x then x - y else y - x

/-- Exact rational absolute difference `|a - b|`. -/
def dist (a b : Adv) : Adv :=
  ⟨natDist (a.num * b.den) (b.num * a.den), a.den * b.den, Nat.mul_pos a.pos b.pos⟩

/-- Exact sum over an arbitrary finite list of advantages. -/
def sum : List Adv → Adv
  | [] => zero
  | x :: xs => x + sum xs

/-! ### Helper lemmas on `natDist` -/

theorem natDist_self (x : Nat) : natDist x x = 0 := by
  simp [natDist]

theorem natDist_comm (x y : Nat) : natDist x y = natDist y x := by
  unfold natDist
  split <;> split <;> omega

theorem natDist_triangle (x y z : Nat) :
    natDist x z ≤ natDist x y + natDist y z := by
  unfold natDist
  split <;> split <;> split <;> omega

theorem natDist_mul_right (x y k : Nat) :
    natDist (x * k) (y * k) = natDist x y * k := by
  unfold natDist
  by_cases hk : k = 0
  · subst hk; simp
  · have hpos : 0 < k := Nat.pos_of_ne_zero hk
    by_cases h : y ≤ x
    · have hm : y * k ≤ x * k := Nat.mul_le_mul_right k h
      simp [h, hm, Nat.sub_mul]
    · have hgt : x < y := Nat.lt_of_not_ge h
      have hm : ¬ (y * k ≤ x * k) := Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right hgt hpos)
      simp [h, hm, Nat.sub_mul]

theorem le_add_natDist (x y : Nat) : x ≤ y + natDist x y := by
  unfold natDist
  split <;> omega

/-! ### Order and equivalence laws -/

theorem eqv_refl (a : Adv) : eqv a a := rfl

theorem eqv_symm {a b : Adv} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : Adv} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  apply Nat.eq_of_mul_eq_mul_right b.pos
  calc
    a.num * c.den * b.den = a.num * b.den * c.den := by
      rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
    _ = b.num * a.den * c.den := by rw [hab]
    _ = b.num * c.den * a.den := by
      rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
    _ = c.num * b.den * a.den := by rw [hbc]
    _ = c.num * a.den * b.den := by
      rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]

theorem le_refl (a : Adv) : a ≤ a := Nat.le_refl _

theorem le_of_eqv {a b : Adv} (h : eqv a b) : a ≤ b := Nat.le_of_eq h

theorem le_antisymm_eqv {a b : Adv} (hab : a ≤ b) (hba : b ≤ a) : eqv a b :=
  Nat.le_antisymm hab hba

theorem le_trans {a b c : Adv} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  apply Nat.le_of_mul_le_mul_right _ b.pos
  calc
    a.num * c.den * b.den = a.num * b.den * c.den := by
      rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
    _ ≤ b.num * a.den * c.den := Nat.mul_le_mul_right c.den hab
    _ = b.num * c.den * a.den := by
      rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
    _ ≤ c.num * b.den * a.den := Nat.mul_le_mul_right a.den hbc
    _ = c.num * a.den * b.den := by
      rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]

theorem le_total (a b : Adv) : a ≤ b ∨ b ≤ a := Nat.le_total _ _

theorem not_le_of_lt {a b : Adv} (h : a < b) : ¬ (b ≤ a) := Nat.not_le_of_gt h

theorem lt_of_lt_of_le {a b c : Adv} (hab : a < b) (hbc : b ≤ c) : a < c := by
  apply Nat.lt_of_mul_lt_mul_right (a := b.den)
  calc
    a.num * c.den * b.den = a.num * b.den * c.den := by
      rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
    _ < b.num * a.den * c.den := Nat.mul_lt_mul_of_pos_right hab c.pos
    _ = b.num * c.den * a.den := by
      rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
    _ ≤ c.num * b.den * a.den := Nat.mul_le_mul_right a.den hbc
    _ = c.num * a.den * b.den := by
      rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]

theorem zero_le (a : Adv) : zero ≤ a := by
  show 0 * a.den ≤ a.num * 1
  simp

theorem pos_iff (a : Adv) : zero < a ↔ 0 < a.num := by
  show 0 * a.den < a.num * 1 ↔ 0 < a.num
  simp

/-! ### Addition laws -/

theorem add_comm_eqv (a b : Adv) : eqv (a + b) (b + a) := by
  show (a.num * b.den + b.num * a.den) * (b.den * a.den) =
    (b.num * a.den + a.num * b.den) * (a.den * b.den)
  rw [Nat.add_comm (a.num * b.den), Nat.mul_comm b.den a.den]

theorem add_zero_eqv (a : Adv) : eqv (a + zero) a := by
  show (a.num * 1 + 0 * a.den) * a.den = a.num * (a.den * 1)
  simp

theorem zero_add_eqv (a : Adv) : eqv (zero + a) a := by
  show (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den)
  simp

theorem add_assoc_eqv (a b c : Adv) : eqv ((a + b) + c) (a + (b + c)) := by
  show ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
    (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * (a.den * b.den * c.den)
  have hden : a.den * (b.den * c.den) = a.den * b.den * c.den := (Nat.mul_assoc _ _ _).symm
  rw [hden]
  apply congrArg (· * (a.den * b.den * c.den))
  rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
  have h1 : a.num * b.den * c.den = a.num * (b.den * c.den) := Nat.mul_assoc _ _ _
  have h2 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have h3 : c.num * (a.den * b.den) = c.num * b.den * a.den := by
    rw [Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [h1, h2, h3]

theorem le_add_right (a b : Adv) : a ≤ a + b := by
  show a.num * (a.den * b.den) ≤ (a.num * b.den + b.num * a.den) * a.den
  rw [Nat.add_mul]
  have h1 : a.num * (a.den * b.den) = a.num * b.den * a.den := by
    rw [Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [h1]
  exact Nat.le_add_right _ _

theorem le_add_left (a b : Adv) : b ≤ a + b :=
  le_trans (le_add_right b a) (le_of_eqv (add_comm_eqv b a))

theorem lt_add_of_pos_right (a b : Adv) (hb : zero < b) : a < a + b := by
  show a.num * (a.den * b.den) < (a.num * b.den + b.num * a.den) * a.den
  have hbn : 0 < b.num := (pos_iff b).mp hb
  have hpos : 0 < b.num * a.den * a.den :=
    Nat.mul_pos (Nat.mul_pos hbn a.pos) a.pos
  rw [Nat.add_mul]
  have h1 : a.num * (a.den * b.den) = a.num * b.den * a.den := by
    rw [Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [h1]
  omega

theorem lt_add_of_pos_left (a b : Adv) (ha : zero < a) : b < a + b :=
  lt_of_lt_of_le (lt_add_of_pos_right b a ha) (le_of_eqv (add_comm_eqv b a))

theorem add_le_add_right {a b : Adv} (c : Adv) (h : a ≤ b) : a + c ≤ b + c := by
  show (a.num * c.den + c.num * a.den) * (b.den * c.den) ≤
    (b.num * c.den + c.num * b.den) * (a.den * c.den)
  rw [Nat.add_mul, Nat.add_mul]
  have h1 : a.num * c.den * (b.den * c.den) ≤ b.num * c.den * (a.den * c.den) := by
    have e1 : a.num * c.den * (b.den * c.den) = (a.num * b.den) * (c.den * c.den) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm c.den b.den c.den, ← Nat.mul_assoc]
    have e2 : b.num * c.den * (a.den * c.den) = (b.num * a.den) * (c.den * c.den) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm c.den a.den c.den, ← Nat.mul_assoc]
    rw [e1, e2]
    exact Nat.mul_le_mul_right _ h
  have h2 : c.num * a.den * (b.den * c.den) = c.num * b.den * (a.den * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm a.den b.den c.den, ← Nat.mul_assoc]
  rw [h2]
  exact Nat.add_le_add_right h1 _

theorem add_le_add_left {a b : Adv} (c : Adv) (h : a ≤ b) : c + a ≤ c + b :=
  le_trans (le_of_eqv (add_comm_eqv c a))
    (le_trans (add_le_add_right c h) (le_of_eqv (add_comm_eqv b c)))

theorem add_le_add {a b c d : Adv} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right c hab) (add_le_add_left b hcd)

/-! ### Multiplication and scaling laws -/

theorem mul_comm_eqv (a b : Adv) : eqv (a * b) (b * a) := by
  show a.num * b.num * (b.den * a.den) = b.num * a.num * (a.den * b.den)
  rw [Nat.mul_comm a.num b.num, Nat.mul_comm b.den a.den]

theorem mul_assoc_eqv (a b c : Adv) : eqv ((a * b) * c) (a * (b * c)) := by
  show a.num * b.num * c.num * (a.den * (b.den * c.den)) =
    a.num * (b.num * c.num) * (a.den * b.den * c.den)
  rw [Nat.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]

theorem mul_zero_eqv (a : Adv) : eqv (a * zero) zero := by
  show a.num * 0 * 1 = 0 * (a.den * 1)
  simp

theorem mul_one_eqv (a : Adv) : eqv (a * one) a := by
  show a.num * 1 * a.den = a.num * (a.den * 1)
  simp

theorem mul_le_mul {a b c d : Adv} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  show (a.num * c.num) * (b.den * d.den) ≤ (b.num * d.num) * (a.den * c.den)
  have e1 : (a.num * c.num) * (b.den * d.den) = (a.num * b.den) * (c.num * d.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm c.num b.den d.den, ← Nat.mul_assoc]
  have e2 : (b.num * d.num) * (a.den * c.den) = (b.num * a.den) * (d.num * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm d.num a.den c.den, ← Nat.mul_assoc]
  rw [e1, e2]
  exact Nat.mul_le_mul hab hcd

theorem scale_zero_eqv (a : Adv) : eqv (scale 0 a) zero := by
  show 0 * a.num * 1 = 0 * a.den
  simp

theorem scale_one_eqv (a : Adv) : eqv (scale 1 a) a := by
  show 1 * a.num * a.den = a.num * a.den
  simp

theorem scale_succ_eqv (q : Nat) (a : Adv) : eqv (scale (q + 1) a) (scale q a + a) := by
  show (q + 1) * a.num * (a.den * a.den) = (q * a.num * a.den + a.num * a.den) * a.den
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]

theorem scale_add_eqv (m n : Nat) (a : Adv) :
    eqv (scale (m + n) a) (scale m a + scale n a) := by
  show (m + n) * a.num * (a.den * a.den) =
    (m * a.num * a.den + n * a.num * a.den) * a.den
  simp only [Nat.add_mul, Nat.mul_assoc]

theorem scale_distrib_eqv (q : Nat) (a b : Adv) :
    eqv (scale q (a + b)) (scale q a + scale q b) := by
  show q * (a.num * b.den + b.num * a.den) * (a.den * b.den) =
    (q * a.num * b.den + q * b.num * a.den) * (a.den * b.den)
  rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]

theorem scale_mul_eqv (m n : Nat) (a : Adv) :
    eqv (scale (m * n) a) (scale m (scale n a)) := by
  show (m * n) * a.num * a.den = m * (n * a.num) * a.den
  simp only [Nat.mul_assoc]

theorem scale_le_scale {m n : Nat} {a b : Adv} (hmn : m ≤ n) (hab : a ≤ b) :
    scale m a ≤ scale n b := by
  show m * a.num * b.den ≤ n * b.num * a.den
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul hmn hab

theorem scale_mono_left {m n : Nat} (hmn : m ≤ n) (a : Adv) :
    scale m a ≤ scale n a := scale_le_scale hmn (le_refl a)

theorem scale_mono_right (q : Nat) {a b : Adv} (hab : a ≤ b) :
    scale q a ≤ scale q b := scale_le_scale (Nat.le_refl q) hab

theorem scale_pos {q : Nat} {a : Adv} (hq : 0 < q) (ha : zero < a) :
    zero < scale q a := by
  rw [pos_iff] at ha ⊢
  exact Nat.mul_pos hq ha

theorem scale_lt_scale_left {m n : Nat} {a : Adv} (hmn : m < n) (ha : zero < a) :
    scale m a < scale n a := by
  show m * a.num * a.den < n * a.num * a.den
  have hpos : 0 < a.num * a.den := Nat.mul_pos ((pos_iff a).mp ha) a.pos
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right hmn hpos

/-! ### Birthday collision properties -/

theorem birthday_zero (bits : Nat) : eqv (birthday 0 bits) zero := by
  show 0 * (0 - 1) * 1 = 0 * (2 * 2 ^ bits)
  simp

theorem birthday_one (bits : Nat) : eqv (birthday 1 bits) zero := by
  show 1 * (1 - 1) * 1 = 0 * (2 * 2 ^ bits)
  simp

theorem birthday_two (bits : Nat) : eqv (birthday 2 bits) (pow2Inv bits) := by
  show 2 * (2 - 1) * 2 ^ bits = 1 * (2 * 2 ^ bits)
  simp

theorem birthday_pos {q : Nat} (hq : 2 ≤ q) (bits : Nat) : zero < birthday q bits := by
  rw [pos_iff]
  show 0 < q * (q - 1)
  have h1 : 0 < q := by omega
  have h2 : 0 < q - 1 := by omega
  exact Nat.mul_pos h1 h2

/-! ### Metric / triangle inequality laws -/

theorem dist_self_eqv (a : Adv) : eqv (dist a a) zero := by
  show natDist (a.num * a.den) (a.num * a.den) * 1 = 0 * (a.den * a.den)
  simp [natDist_self]

theorem dist_comm_eqv (a b : Adv) : eqv (dist a b) (dist b a) := by
  show natDist (a.num * b.den) (b.num * a.den) * (b.den * a.den) =
    natDist (b.num * a.den) (a.num * b.den) * (a.den * b.den)
  rw [natDist_comm, Nat.mul_comm b.den a.den]

theorem dist_eqv_of_eqv {a b c d : Adv} (hac : eqv a c) (hbd : eqv b d) :
    eqv (dist a b) (dist c d) := by
  show natDist (a.num * b.den) (b.num * a.den) * (c.den * d.den) =
    natDist (c.num * d.den) (d.num * c.den) * (a.den * b.den)
  rw [← natDist_mul_right, ← natDist_mul_right]
  have e1 : a.num * b.den * (c.den * d.den) = c.num * d.den * (a.den * b.den) := by
    calc
      a.num * b.den * (c.den * d.den) = (a.num * c.den) * (b.den * d.den) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm b.den c.den d.den, ← Nat.mul_assoc]
      _ = (c.num * a.den) * (b.den * d.den) := by rw [hac]
      _ = c.num * d.den * (a.den * b.den) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm a.den b.den d.den, Nat.mul_comm a.den b.den]
        rw [Nat.mul_comm b.den a.den]
        -- Reassociate cleanly:
        calc
          c.num * (b.den * (a.den * d.den)) = c.num * (d.den * (a.den * b.den)) := by
            apply congrArg (c.num * ·)
            rw [Nat.mul_comm a.den d.den, Nat.mul_left_comm b.den d.den a.den, Nat.mul_comm b.den a.den]
          _ = c.num * d.den * (a.den * b.den) := (Nat.mul_assoc _ _ _).symm
  have e2 : b.num * a.den * (c.den * d.den) = d.num * c.den * (a.den * b.den) := by
    calc
      b.num * a.den * (c.den * d.den) = (b.num * d.den) * (a.den * c.den) := by
        rw [Nat.mul_assoc, Nat.mul_comm c.den d.den, Nat.mul_left_comm a.den d.den c.den,
          ← Nat.mul_assoc]
      _ = (d.num * b.den) * (a.den * c.den) := by rw [hbd]
      _ = d.num * c.den * (a.den * b.den) := by
        rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, Nat.mul_left_comm b.den c.den a.den,
          Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  rw [e1, e2]

theorem dist_triangle (a b c : Adv) : dist a c ≤ dist a b + dist b c := by
  show natDist (a.num * c.den) (c.num * a.den) * (a.den * b.den * (b.den * c.den)) ≤
    (natDist (a.num * b.den) (b.num * a.den) * (b.den * c.den) +
      natDist (b.num * c.den) (c.num * b.den) * (a.den * b.den)) * (a.den * c.den)
  let A := a.num * b.den * c.den
  let B := b.num * a.den * c.den
  let C := c.num * a.den * b.den
  have htri : natDist A C ≤ natDist A B + natDist B C := natDist_triangle A B C
  have hAC : natDist (a.num * c.den) (c.num * a.den) * b.den = natDist A C := by
    rw [← natDist_mul_right]
    have e1 : a.num * c.den * b.den = A := by
      show a.num * c.den * b.den = a.num * b.den * c.den
      rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
    rw [e1]
  have hAB : natDist (a.num * b.den) (b.num * a.den) * c.den = natDist A B := by
    rw [← natDist_mul_right]
  have hBC : natDist (b.num * c.den) (c.num * b.den) * a.den = natDist B C := by
    rw [← natDist_mul_right]
    have e1 : b.num * c.den * a.den = B := by
      show b.num * c.den * a.den = b.num * a.den * c.den
      rw [Nat.mul_assoc, Nat.mul_comm c.den a.den, ← Nat.mul_assoc]
    have e2 : c.num * b.den * a.den = C := by
      show c.num * b.den * a.den = c.num * a.den * b.den
      rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
    rw [e1, e2]
  have hLHS : natDist (a.num * c.den) (c.num * a.den) * (a.den * b.den * (b.den * c.den)) =
      natDist A C * (b.den * (a.den * c.den)) := by
    rw [← hAC]
    calc
      natDist (a.num * c.den) (c.num * a.den) * (a.den * b.den * (b.den * c.den))
          = natDist (a.num * c.den) (c.num * a.den) * (b.den * (b.den * (a.den * c.den))) := by
            apply congrArg (natDist (a.num * c.den) (c.num * a.den) * ·)
            rw [Nat.mul_comm a.den b.den, Nat.mul_assoc b.den a.den (b.den * c.den),
              Nat.mul_left_comm a.den b.den c.den]
      _ = (natDist (a.num * c.den) (c.num * a.den) * b.den) * (b.den * (a.den * c.den)) := by
            rw [Nat.mul_assoc]
  have hRHS : (natDist (a.num * b.den) (b.num * a.den) * (b.den * c.den) +
        natDist (b.num * c.den) (c.num * b.den) * (a.den * b.den)) * (a.den * c.den) =
      (natDist A B + natDist B C) * (b.den * (a.den * c.den)) := by
    have t1 : natDist (a.num * b.den) (b.num * a.den) * (b.den * c.den) = natDist A B * b.den := by
      rw [← hAB, Nat.mul_comm b.den c.den, ← Nat.mul_assoc]
    have t2 : natDist (b.num * c.den) (c.num * b.den) * (a.den * b.den) = natDist B C * b.den := by
      rw [← hBC, ← Nat.mul_assoc]
    rw [t1, t2, ← Nat.add_mul, Nat.mul_assoc]
  rw [hLHS, hRHS]
  exact Nat.mul_le_mul_right _ htri

theorem le_add_dist (a b : Adv) : a ≤ b + dist a b := by
  show a.num * (b.den * (a.den * b.den)) ≤
    (b.num * (a.den * b.den) + natDist (a.num * b.den) (b.num * a.den) * b.den) * a.den
  have h := le_add_natDist (a.num * b.den) (b.num * a.den)
  have hm := Nat.mul_le_mul_right (a.den * b.den) h
  have e1 : a.num * b.den * (a.den * b.den) = a.num * (b.den * (a.den * b.den)) := by
    rw [Nat.mul_assoc]
  have e2 : (b.num * a.den + natDist (a.num * b.den) (b.num * a.den)) * (a.den * b.den) =
      (b.num * (a.den * b.den) + natDist (a.num * b.den) (b.num * a.den) * b.den) * a.den := by
    rw [Nat.add_mul, Nat.add_mul]
    have s1 : b.num * a.den * (a.den * b.den) = b.num * (a.den * b.den) * a.den := by
      rw [Nat.mul_assoc, Nat.mul_comm a.den (a.den * b.den), ← Nat.mul_assoc]
    have s2 : natDist (a.num * b.den) (b.num * a.den) * (a.den * b.den) =
        natDist (a.num * b.den) (b.num * a.den) * b.den * a.den := by
      rw [Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
    rw [s1, s2]
  rw [← e1, ← e2]
  exact hm

theorem le_of_dist_zero {a b bound : Adv} (hd : dist a b ≤ bound) (hb : eqv b zero) :
    a ≤ bound := by
  have h1 : a ≤ b + dist a b := le_add_dist a b
  have h2 : b + dist a b ≤ zero + bound := add_le_add (le_of_eqv hb) hd
  exact le_trans (le_trans h1 h2) (le_of_eqv (zero_add_eqv bound))

/-! ### Finite list sums and union bound -/

theorem sum_nil : sum [] = zero := rfl

theorem sum_cons (x : Adv) (xs : List Adv) : sum (x :: xs) = x + sum xs := rfl

theorem sum_singleton_eqv (x : Adv) : eqv (sum [x]) x := add_zero_eqv x

theorem sum_append_eqv (xs ys : List Adv) : eqv (sum (xs ++ ys)) (sum xs + sum ys) := by
  induction xs with
  | nil =>
    simp [sum]
    exact eqv_symm (zero_add_eqv (sum ys))
  | cons x xs ih =>
    simp only [List.cons_append, sum]
    have h1 : eqv (x + sum (xs ++ ys)) (x + (sum xs + sum ys)) := by
      apply le_antisymm_eqv
      · exact add_le_add_left x (le_of_eqv ih)
      · exact add_le_add_left x (le_of_eqv (eqv_symm ih))
    exact eqv_trans h1 (eqv_symm (add_assoc_eqv x (sum xs) (sum ys)))

/-- Pointwise `≤` relation over two equal-length lists of advantages. -/
inductive PointwiseLe : List Adv → List Adv → Prop where
  | nil : PointwiseLe [] []
  | cons {x y : Adv} {xs ys : List Adv} :
      x ≤ y → PointwiseLe xs ys → PointwiseLe (x :: xs) (y :: ys)

theorem sum_le_sum : ∀ {xs ys : List Adv},
    PointwiseLe xs ys → sum xs ≤ sum ys
  | [], [], .nil => le_refl zero
  | _ :: _, _ :: _, .cons hxy hrest => add_le_add hxy (sum_le_sum hrest)

theorem sum_replicate_eqv (n : Nat) (a : Adv) :
    eqv (sum (List.replicate n a)) (scale n a) := by
  induction n with
  | zero =>
    simp [sum]
    exact eqv_symm (scale_zero_eqv a)
  | succ k ih =>
    simp only [List.replicate_succ, sum]
    have h1 : eqv (a + sum (List.replicate k a)) (a + scale k a) := by
      apply le_antisymm_eqv
      · exact add_le_add_left a (le_of_eqv ih)
      · exact add_le_add_left a (le_of_eqv (eqv_symm ih))
    exact eqv_trans h1 (eqv_trans (add_comm_eqv a (scale k a)) (eqv_symm (scale_succ_eqv k a)))

/-- Finite union bound: if an event probability `p` is bounded by the sum of
    arbitrary finite sub-event probabilities `events` and each sub-event is
    bounded pointwise by `bounds`, then `p ≤ sum bounds`. -/
theorem unionBound {p : Adv} {events bounds : List Adv}
    (hcover : p ≤ sum events)
    (hpoint : PointwiseLe events bounds) :
    p ≤ sum bounds :=
  le_trans hcover (sum_le_sum hpoint)

theorem pointwise_replicate {eps : Adv} : ∀ (events : List Adv),
    (∀ e ∈ events, e ≤ eps) → PointwiseLe events (List.replicate events.length eps)
  | [], _ => .nil
  | x :: xs, h =>
    .cons (h x (List.Mem.head xs))
      (pointwise_replicate xs (fun e he => h e (List.Mem.tail x he)))

/-- Uniform finite union bound over `n` events each bounded by `eps`. -/
theorem unionBound_uniform {p eps : Adv} {events : List Adv}
    (hcover : p ≤ sum events)
    (hbound : ∀ e ∈ events, e ≤ eps) :
    p ≤ scale events.length eps :=
  le_trans (unionBound hcover (pointwise_replicate events hbound))
    (le_of_eqv (sum_replicate_eqv events.length eps))

/-! ### Game-hopping chain lemmas -/

/-- Exact list of adjacent game-hop distances `[|P₀ - P₁|, ..., |P_{k-1} - P_k|]`. -/
def hopDiffs (P : Nat → Adv) : Nat → List Adv
  | 0 => []
  | k + 1 => hopDiffs P k ++ [dist (P k) (P (k + 1))]

/-- Game-hopping chain lemma: `|P₀ - P_k| ≤ ∑_{i=0}^{k-1} |P_i - P_{i+1}|`. -/
theorem hopChain (P : Nat → Adv) : ∀ k : Nat,
    dist (P 0) (P k) ≤ sum (hopDiffs P k)
  | 0 => le_of_eqv (dist_self_eqv (P 0))
  | k + 1 => by
    have ih := hopChain P k
    have h1 : dist (P 0) (P (k + 1)) ≤ dist (P 0) (P k) + dist (P k) (P (k + 1)) :=
      dist_triangle (P 0) (P k) (P (k + 1))
    have h2 : dist (P 0) (P k) + dist (P k) (P (k + 1)) ≤
        sum (hopDiffs P k) + dist (P k) (P (k + 1)) :=
      add_le_add_right _ ih
    have h3 : sum (hopDiffs P k) + dist (P k) (P (k + 1)) ≤
        sum (hopDiffs P k) + sum [dist (P k) (P (k + 1))] :=
      add_le_add_left _ (le_of_eqv (eqv_symm (sum_singleton_eqv _)))
    have h4 : eqv (sum (hopDiffs P k) + sum [dist (P k) (P (k + 1))])
        (sum (hopDiffs P k ++ [dist (P k) (P (k + 1))])) :=
      eqv_symm (sum_append_eqv _ _)
    exact le_trans (le_trans (le_trans h1 h2) h3) (le_of_eqv h4)

/-- Indexed bounded game-hopping: if every hop `i < k` satisfies
    `|P_i - P_{i+1}| ≤ bound i`, then `|P₀ - P_k| ≤ ∑_{i < k} bound i`. -/
theorem hopChain_bounded (P bound : Nat → Adv) : ∀ k : Nat,
    (∀ i, i < k → dist (P i) (P (i + 1)) ≤ bound i) →
    dist (P 0) (P k) ≤ sum ((List.range k).map bound)
  | 0, _ => le_of_eqv (dist_self_eqv (P 0))
  | k + 1, h => by
    have ih := hopChain_bounded P bound k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hstep := h k (Nat.lt_succ_self k)
    have h1 : dist (P 0) (P (k + 1)) ≤ dist (P 0) (P k) + dist (P k) (P (k + 1)) :=
      dist_triangle (P 0) (P k) (P (k + 1))
    have h2 : dist (P 0) (P k) + dist (P k) (P (k + 1)) ≤
        sum ((List.range k).map bound) + bound k :=
      add_le_add ih hstep
    have h3 : sum ((List.range k).map bound) + bound k ≤
        sum ((List.range k).map bound) + sum [bound k] :=
      add_le_add_left _ (le_of_eqv (eqv_symm (sum_singleton_eqv _)))
    have hrange : (List.range (k + 1)).map bound = (List.range k).map bound ++ [bound k] := by
      rw [List.range_succ, List.map_append]
      rfl
    have h4 : eqv (sum ((List.range k).map bound) + sum [bound k])
        (sum ((List.range (k + 1)).map bound)) := by
      rw [hrange]
      exact eqv_symm (sum_append_eqv _ _)
    exact le_trans (le_trans (le_trans h1 h2) h3) (le_of_eqv h4)

theorem map_const_range (k : Nat) (eps : Adv) :
    (List.range k).map (fun _ => eps) = List.replicate k eps := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, ih]
    simp [List.replicate_succ']

/-- Uniform `k`-step hybrid argument: if each of `k` hybrids moves the probability
    by at most `eps`, then `|P₀ - P_k| ≤ k * eps`. -/
theorem hopChain_uniform (P : Nat → Adv) (eps : Adv) (k : Nat)
    (h : ∀ i, i < k → dist (P i) (P (i + 1)) ≤ eps) :
    dist (P 0) (P k) ≤ scale k eps := by
  have hb := hopChain_bounded P (fun _ => eps) k h
  rw [map_const_range] at hb
  exact le_trans hb (le_of_eqv (sum_replicate_eqv k eps))

/-- Left-or-right distinguishing game corollary: if game `k` is bit-independent
    (`P k ≈ 1/2`), then the real advantage `|P₀ - 1/2|` is bounded by the sum
    of hop distances. -/
theorem hopChain_leftRight (P : Nat → Adv) (k : Nat)
    (hideal : eqv (P k) half) :
    dist (P 0) half ≤ sum (hopDiffs P k) := by
  have heq : eqv (dist (P 0) half) (dist (P 0) (P k)) :=
    dist_eqv_of_eqv (eqv_refl (P 0)) (eqv_symm hideal)
  exact le_trans (le_of_eqv heq) (hopChain P k)

end Adv

end Ghost.Security

#print axioms Ghost.Security.Adv.eqv_trans
#print axioms Ghost.Security.Adv.le_trans
#print axioms Ghost.Security.Adv.add_le_add
#print axioms Ghost.Security.Adv.mul_le_mul
#print axioms Ghost.Security.Adv.scale_le_scale
#print axioms Ghost.Security.Adv.scale_add_eqv
#print axioms Ghost.Security.Adv.scale_distrib_eqv
#print axioms Ghost.Security.Adv.birthday_pos
#print axioms Ghost.Security.Adv.dist_triangle
#print axioms Ghost.Security.Adv.le_of_dist_zero
#print axioms Ghost.Security.Adv.unionBound
#print axioms Ghost.Security.Adv.unionBound_uniform
#print axioms Ghost.Security.Adv.hopChain
#print axioms Ghost.Security.Adv.hopChain_bounded
#print axioms Ghost.Security.Adv.hopChain_uniform
#print axioms Ghost.Security.Adv.hopChain_leftRight
