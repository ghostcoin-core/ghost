/- Concrete out-of-domain evaluator correspondence over BabyBear (p = 2^31 - 2^27 + 1)
   and its degree-8 binomial extension EF8 = BB[X] / (X^8 - 11):
   - BabyBear prime field and EF8 commutative ring laws
   - Periodic column interpolation across all three branches (on-domain,
     zero-point mean branch, adjusted-weight barycentric branch) and periodic folding
   - Symbolic AIR AST evaluation vs. concrete ordered VerifierConstraintFolder
     accumulation (`acc = acc * α + sel * expr`) on both opening rows (`ζ`, `g * ζ`)
   - Exact algebraic equivalence between symbolic AIR satisfaction and folded
     constraint vanishing / quotient division, plus ordered public-value forwarding (0..655). -/
import ExtractedRust
import RustBuilderProofs

namespace Ghost.CodeProofs.Evaluator

open Ghost.CodeProofs.Rust

/-! ## 1. BabyBear Prime Field (`p = 2013265921`) -/

def p : Nat := 2013265921
def W : Nat := 11

theorem p_pos : 0 < p := by decide
theorem p_eq_rust : p = BABYBEAR_PRIME := rfl

private def primeInterval (start : Nat) : Nat → Bool
  | 0 => decide (p % start ≠ 0)
  | n + 1 => primeInterval start n && primeInterval (start + 2^n) n

private theorem p_rangeA : primeInterval 2 14 = true := by decide +kernel
private theorem p_rangeB : primeInterval 16386 14 = true := by decide +kernel
private theorem p_rangeC : primeInterval 32770 13 = true := by decide +kernel
private theorem p_rangeD : primeInterval 40962 12 = true := by decide +kernel

private theorem primeInterval_spec {n start d : Nat} (h : primeInterval start n = true)
    (lo : start ≤ d) (hi : d < start + 2^n) : p % d ≠ 0 := by
  induction n generalizing start with
  | zero =>
    simp only [Nat.pow_zero] at hi
    have eq : start = d := by omega
    simpa [primeInterval, eq] using h
  | succ n ih =>
    simp only [primeInterval, Bool.and_eq_true] at h
    rw [Nat.pow_succ] at hi
    by_cases mid : d < start + 2^n
    · exact ih h.left lo mid
    · exact ih h.right (by omega) (by omega)

theorem p_prime_divisors {d : Nat} (h : d ∣ p) : d = 1 ∨ d = p := by
  have large : ∀ a, a ∣ p → 2 ≤ a → 45058 ≤ a := by
    intro a ha two
    have hz := Nat.mod_eq_zero_of_dvd ha
    by_cases a1 : a < 16386
    · exact False.elim (primeInterval_spec p_rangeA two a1 hz)
    by_cases a2 : a < 32770
    · exact False.elim (primeInterval_spec p_rangeB (by omega) a2 hz)
    by_cases a3 : a < 40962
    · exact False.elim (primeInterval_spec p_rangeC (by omega) a3 hz)
    by_cases a4 : a < 45058
    · exact False.elim (primeInterval_spec p_rangeD (by omega) a4 hz)
    · omega
  obtain ⟨e, he⟩ := h
  by_cases hd : d = 1
  · exact Or.inl hd
  by_cases he1 : e = 1
  · rw [he1, Nat.mul_one] at he
    exact Or.inr he.symm
  have pos := Nat.pos_of_mul_pos_left (show 0 < d * e from he ▸ p_pos)
  have pos' := Nat.pos_of_mul_pos_right (show 0 < d * e from he ▸ p_pos)
  have hlarge := Nat.mul_le_mul (large d ⟨e, he⟩ (by omega))
    (large e ⟨d, he.trans (Nat.mul_comm d e)⟩ (by omega))
  rw [← he] at hlarge
  unfold p at hlarge
  omega

theorem p_zero_product {a b : Nat} (h : (a * b) % p = 0) :
    a % p = 0 ∨ b % p = 0 := by
  have hh : p ∣ Nat.gcd p a * b :=
    Nat.dvd_gcd_mul_iff_dvd_mul.mpr (Nat.dvd_of_mod_eq_zero h)
  rcases p_prime_divisors (Nat.gcd_dvd_left p a) with eq | eq
  · rw [eq, Nat.one_mul] at hh
    exact Or.inr (Nat.mod_eq_zero_of_dvd hh)
  · have dv := Nat.gcd_dvd_right p a
    rw [eq] at dv
    exact Or.inl (Nat.mod_eq_zero_of_dvd dv)

structure BB where
  val : Nat
  lt : val < p
  deriving DecidableEq, Repr

namespace BB

@[ext]
theorem ext {a b : BB} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

def ofNat (n : Nat) : BB := ⟨n % p, Nat.mod_lt n p_pos⟩
def zero : BB := ⟨0, p_pos⟩
def one : BB := ⟨1, by decide⟩
def w : BB := ⟨W, by decide⟩

def add (a b : BB) : BB := ⟨(a.val + b.val) % p, Nat.mod_lt _ p_pos⟩
def neg (a : BB) : BB := ⟨(p - a.val) % p, Nat.mod_lt _ p_pos⟩
def sub (a b : BB) : BB := add a (neg b)
def mul (a b : BB) : BB := ⟨(a.val * b.val) % p, Nat.mod_lt _ p_pos⟩

def pow (a : BB) : Nat → BB
  | 0 => one
  | n + 1 => mul a (pow a n)

/-- Fast binary exponentiation in BabyBear. -/
def fastPow (base : BB) (exp : Nat) : BB :=
  go base exp one
where
  go (b : BB) (e : Nat) (acc : BB) : BB :=
    if h : e = 0 then acc
    else
      let acc' := if e % 2 == 1 then mul acc b else acc
      go (mul b b) (e / 2) acc'
  termination_by e
  decreasing_by omega

/-- Extended Euclidean inverse in `BB` for nonzero elements (`0⁻¹ = 0`). -/
def inv (a : BB) : BB :=
  if a.val == 0 then zero else fastPow a (p - 2)

instance : Zero BB := ⟨zero⟩
instance : One BB := ⟨one⟩
instance : Add BB := ⟨add⟩
instance : Neg BB := ⟨neg⟩
instance : Sub BB := ⟨sub⟩
instance : Mul BB := ⟨mul⟩
instance : HPow BB Nat BB := ⟨pow⟩

theorem add_comm (a b : BB) : a + b = b + a := by
  apply ext; change (a.val + b.val) % p = (b.val + a.val) % p; rw [Nat.add_comm]

theorem add_assoc (a b c : BB) : (a + b) + c = a + (b + c) := by
  apply ext
  change ((a.val + b.val) % p + c.val) % p = (a.val + (b.val + c.val) % p) % p
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem zero_add (a : BB) : 0 + a = a := by
  apply ext
  change (0 + a.val) % p = a.val
  rw [Nat.zero_add, Nat.mod_eq_of_lt a.lt]

theorem add_zero (a : BB) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : BB) : a + (-a) = 0 := by
  apply ext
  change (a.val + (p - a.val) % p) % p = 0
  rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt a.lt), Nat.mod_self]

theorem sub_eq_add_neg (a b : BB) : a - b = a + (-b) := rfl

theorem sub_self (a : BB) : a - a = 0 := add_neg_cancel a

theorem mul_comm (a b : BB) : a * b = b * a := by
  apply ext; change (a.val * b.val) % p = (b.val * a.val) % p; rw [Nat.mul_comm]

theorem mul_assoc (a b c : BB) : (a * b) * c = a * (b * c) := by
  apply ext
  change ((a.val * b.val) % p * c.val) % p = (a.val * ((b.val * c.val) % p)) % p
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem one_mul (a : BB) : 1 * a = a := by
  apply ext
  change (1 * a.val) % p = a.val
  rw [Nat.one_mul, Nat.mod_eq_of_lt a.lt]

theorem mul_one (a : BB) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem zero_mul (a : BB) : 0 * a = 0 := by
  apply ext; change (0 * a.val) % p = 0; simp

theorem mul_zero (a : BB) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (a b c : BB) : a * (b + c) = a * b + a * c := by
  apply ext
  change (a.val * ((b.val + c.val) % p)) % p = ((a.val * b.val) % p + (a.val * c.val) % p) % p
  rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

theorem right_distrib (a b c : BB) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_mul (a b : BB) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← right_distrib, add_neg_cancel, zero_mul]
  have h2 : (-a) * b = -(a * b) + (a * b + (-a) * b) := by
    rw [← add_assoc, add_comm (-(a * b)), add_neg_cancel, zero_add]
  rw [h2, h, add_zero]

theorem mul_neg (a b : BB) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem no_zero_divisors {a b : BB} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hv : (a.val * b.val) % p = 0 := congrArg BB.val h
  rcases p_zero_product hv with ha | hb
  · left; apply ext; rw [Nat.mod_eq_of_lt a.lt] at ha; exact ha
  · right; apply ext; rw [Nat.mod_eq_of_lt b.lt] at hb; exact hb

theorem pow_zero (a : BB) : a ^ (0 : Nat) = 1 := rfl
theorem pow_succ (a : BB) (n : Nat) : a ^ (n + 1) = a * (a ^ n) := rfl

theorem pow_add (a : BB) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction m with
  | zero => rw [Nat.zero_add, pow_zero, one_mul]
  | succ m ih => rw [Nat.succ_add, pow_succ, pow_succ, ih, mul_assoc]

theorem mul_pow (a b : BB) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp [pow_zero, one_mul]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, mul_assoc, ← mul_assoc b (a ^ n),
        mul_comm b (a ^ n), mul_assoc, mul_assoc]

theorem pow_mul (a : BB) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih => rw [Nat.mul_succ, pow_add, pow_succ, ih, mul_comm]

theorem ofNat_add (a b : Nat) : ofNat (a + b) = ofNat a + ofNat b := by
  apply ext; change (a + b) % p = (a % p + b % p) % p; rw [Nat.mod_add_mod, Nat.add_mod_mod]

theorem ofNat_mul (a b : Nat) : ofNat (a * b) = ofNat a * ofNat b := by
  apply ext; change (a * b) % p = (a % p * (b % p)) % p; rw [Nat.mod_mul_mod, Nat.mul_mod_mod]

theorem ofNat_inj {a b : Nat} (ha : a < p) (hb : b < p) (h : ofNat a = ofNat b) : a = b := by
  have hv := congrArg BB.val h
  change a % p = b % p at hv
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

private def egcd (a b : Nat) : Int × Int :=
  if b = 0 then (1, 0)
  else
    let (u, v) := egcd b (a % b)
    (v, u - ((a / b : Nat) : Int) * v)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero ‹_›)

private theorem egcd_spec (a b : Nat) :
    (a : Int) * (egcd a b).1 + (b : Int) * (egcd a b).2 = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    unfold egcd
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, ↓reduceIte]
      have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      have recEq := ih (a % b) hlt b
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm a b, Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd, ← recEq]
      have hdmNat : b * (a / b) + a % b = a := Nat.div_add_mod a b
      have hdm : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
        have hcast := congrArg (fun n : Nat => (n : Int)) hdmNat
        simpa [Int.natCast_add, Int.natCast_mul] using hcast.symm
      let u := (egcd b (a % b)).1
      let v := (egcd b (a % b)).2
      change (a : Int) * v + (b : Int) * (u - ((a / b : Nat) : Int) * v) =
        (b : Int) * u + ((a % b : Nat) : Int) * v
      rw [hdm, Int.add_mul, Int.mul_sub, Int.mul_assoc]
      omega

/-- Every nonzero element of `BB` has a multiplicative inverse (via Bézout's identity). -/
theorem exists_inv {a : BB} (ha : a ≠ 0) : ∃ b : BB, a * b = 1 := by
  have hpos : 0 < a.val := by
    cases hv : a.val with
    | zero => exfalso; apply ha; exact ext hv
    | succ _ => exact Nat.succ_pos _
  have hcop : Nat.gcd a.val p = 1 := by
    rcases p_prime_divisors (Nat.gcd_dvd_right a.val p) with h1 | hp
    · exact h1
    · exfalso
      have hd : p ∣ a.val := hp ▸ Nat.gcd_dvd_left a.val p
      have hle : p ≤ a.val := Nat.le_of_dvd hpos hd
      exact Nat.not_le.mpr a.lt hle
  have hbez := egcd_spec a.val p
  rw [hcop] at hbez
  let u : Int := (egcd a.val p).1
  let v : Int := (egcd a.val p).2
  let bInt : Int := u % (p : Int)
  have hb_nn : 0 ≤ bInt := Int.emod_nonneg u (by decide : (p : Int) ≠ 0)
  have hb_lt : bInt < (p : Int) := Int.emod_lt_of_pos u (by decide : 0 < (p : Int))
  let bNat : Nat := bInt.toNat
  have hb_eq : (bNat : Int) = bInt := Int.toNat_of_nonneg hb_nn
  have hbNat_lt : bNat < p := by omega
  refine ⟨⟨bNat, hbNat_lt⟩, ?_⟩
  apply ext
  change (a.val * bNat) % p = 1
  have hmodI : ((a.val : Int) * (bNat : Int)) % (p : Int) = 1 := by
    rw [hb_eq]
    have h1 : ((a.val : Int) * (u % (p : Int))) % (p : Int) = ((a.val : Int) * u) % (p : Int) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    have h2 : (a.val : Int) * u = 1 + (p : Int) * (-v) := by
      rw [Int.mul_neg]
      have : (a.val : Int) * u + (p : Int) * v = 1 := hbez
      omega
    rw [h2, Int.add_mul_emod_self_left]
    decide
  have hcast : (((a.val * bNat) % p : Nat) : Int) = (1 : Int) := by
    rw [Int.natCast_emod, Int.natCast_mul]
    exact hmodI
  omega

instance : Std.Associative (· + · : BB → BB → BB) := ⟨BB.add_assoc⟩
instance : Std.Commutative (· + · : BB → BB → BB) := ⟨BB.add_comm⟩
instance : Std.Associative (· * · : BB → BB → BB) := ⟨BB.mul_assoc⟩
instance : Std.Commutative (· * · : BB → BB → BB) := ⟨BB.mul_comm⟩

end BB

/-! ## 2. Degree-8 Binomial Extension `EF8 = BB[X] / (X^8 - 11)` -/

structure EF8 where
  c : Fin 8 → BB

namespace EF8

@[ext]
theorem ext {a b : EF8} (h : ∀ k : Fin 8, a.c k = b.c k) : a = b := by
  cases a; cases b; congr; funext k; exact h k

def beq (a b : EF8) : Bool :=
  (a.c 0 == b.c 0) && (a.c 1 == b.c 1) && (a.c 2 == b.c 2) && (a.c 3 == b.c 3) &&
  (a.c 4 == b.c 4) && (a.c 5 == b.c 5) && (a.c 6 == b.c 6) && (a.c 7 == b.c 7)

theorem beq_iff_eq (a b : EF8) : beq a b = true ↔ a = b := by
  constructor
  · intro h
    simp only [beq, Bool.and_eq_true, _root_.beq_iff_eq] at h
    apply ext; intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact h.1.1.1.1.1.1.1
    | 1, _ => exact h.1.1.1.1.1.1.2
    | 2, _ => exact h.1.1.1.1.1.2
    | 3, _ => exact h.1.1.1.1.2
    | 4, _ => exact h.1.1.1.2
    | 5, _ => exact h.1.1.2
    | 6, _ => exact h.1.2
    | 7, _ => exact h.2
  · intro h; subst h; simp [beq]

instance : DecidableEq EF8 := fun a b =>
  if h : beq a b = true then isTrue ((beq_iff_eq a b).mp h)
  else isFalse (fun heq => h ((beq_iff_eq a b).mpr heq))

def sum8 (f : Fin 8 → BB) : BB :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

theorem sum8_zero : sum8 (fun _ => 0) = 0 := by
  simp [sum8, BB.zero_add]

theorem sum8_add (f g : Fin 8 → BB) : sum8 (fun i => f i + g i) = sum8 f + sum8 g := by
  unfold sum8
  dsimp only
  ac_rfl

theorem sum8_mul_left (s : BB) (f : Fin 8 → BB) :
    s * sum8 f = sum8 (fun i => s * f i) := by
  simp only [sum8, BB.left_distrib]

theorem sum8_mul_right (f : Fin 8 → BB) (s : BB) :
    sum8 f * s = sum8 (fun i => f i * s) := by
  simp only [sum8, BB.right_distrib]

theorem sum8_comm (f : Fin 8 → Fin 8 → BB) :
    sum8 (fun i => sum8 (fun j => f i j)) = sum8 (fun j => sum8 (fun i => f i j)) := by
  change sum8 (fun j => f 0 j) + sum8 (fun j => f 1 j) + sum8 (fun j => f 2 j) +
      sum8 (fun j => f 3 j) + sum8 (fun j => f 4 j) + sum8 (fun j => f 5 j) +
      sum8 (fun j => f 6 j) + sum8 (fun j => f 7 j) =
    sum8 (fun j => f 0 j + f 1 j + f 2 j + f 3 j + f 4 j + f 5 j + f 6 j + f 7 j)
  rw [← sum8_add, ← sum8_add, ← sum8_add, ← sum8_add, ← sum8_add, ← sum8_add, ← sum8_add]

theorem sum8_congr {f g : Fin 8 → BB} (h : ∀ i, f i = g i) : sum8 f = sum8 g := by
  unfold sum8
  rw [h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7]

theorem sum8_ite_eq (target : Fin 8) (v : BB) :
    sum8 (fun j => if j = target then v else 0) = v := by
  cases target with
  | mk t ht =>
    match t, ht with
    | 0, _ => simp [sum8, BB.add_zero]
    | 1, _ => simp [sum8, BB.zero_add, BB.add_zero]
    | 2, _ => simp [sum8, BB.zero_add, BB.add_zero]
    | 3, _ => simp [sum8, BB.zero_add, BB.add_zero]
    | 4, _ => simp [sum8, BB.zero_add, BB.add_zero]
    | 5, _ => simp [sum8, BB.zero_add, BB.add_zero]
    | 6, _ => simp [sum8, BB.zero_add, BB.add_zero]
    | 7, _ => simp [sum8, BB.zero_add, BB.add_zero]

/-- Structure tensor of `BB[X] / (X^8 - W)`: coefficient of `X^k` in `X^i * X^j`. -/
def coeffMul (k i j : Fin 8) : BB :=
  if i.val + j.val == k.val then 1
  else if i.val + j.val == k.val + 8 then BB.w
  else 0

theorem coeffMul_comm (k i j : Fin 8) : coeffMul k i j = coeffMul k j i := by
  unfold coeffMul
  rw [Nat.add_comm i.val j.val]

private def tripleWeight (k i j l : Fin 8) : BB :=
  if i.val + j.val + l.val == k.val then 1
  else if i.val + j.val + l.val == k.val + 8 then BB.w
  else if i.val + j.val + l.val == k.val + 16 then BB.w * BB.w
  else 0

private theorem coeffMul_left_collapse (k i j l : Fin 8) :
    sum8 (fun m => coeffMul k m l * coeffMul m i j) = tripleWeight k i j l := by
  let m0 : Fin 8 := ⟨(i.val + j.val) % 8, Nat.mod_lt _ (by decide)⟩
  have hm : ∀ m : Fin 8, coeffMul k m l * coeffMul m i j =
      if m = m0 then coeffMul k m0 l * coeffMul m0 i j else 0 := by
    intro m
    by_cases hmm : m = m0
    · rw [if_pos hmm, hmm]
    · rw [if_neg hmm]
      have hc : coeffMul m i j = 0 := by
        unfold coeffMul
        have hne : m.val ≠ (i.val + j.val) % 8 := fun heq => hmm (Fin.ext heq)
        have h1 : (i.val + j.val == m.val) = false := by
          simp only [_root_.beq_eq_false_iff_ne]; omega
        have h2 : (i.val + j.val == m.val + 8) = false := by
          simp only [_root_.beq_eq_false_iff_ne]; omega
        simp [h1, h2]
      rw [hc, BB.mul_zero]
  rw [sum8_congr hm, sum8_ite_eq]
  unfold coeffMul tripleWeight
  by_cases hij : i.val + j.val < 8
  · have hm0 : m0.val = i.val + j.val := Nat.mod_eq_of_lt hij
    simp only [hm0, beq_self_eq_true, ↓reduceIte, BB.mul_one]
    have h16 : (i.val + j.val + l.val == k.val + 16) = false := by
      simp only [_root_.beq_eq_false_iff_ne]; omega
    by_cases h1 : i.val + j.val + l.val = k.val
    · simp [h1]
    · by_cases h2 : i.val + j.val + l.val = k.val + 8
      · simp [h2]
      · simp [h1, h2, h16]
  · have hm0 : m0.val = i.val + j.val - 8 := by
      show (i.val + j.val) % 8 = i.val + j.val - 8; omega
    have h1 : (i.val + j.val == m0.val) = false := by
      simp only [_root_.beq_eq_false_iff_ne]; omega
    have h2 : (i.val + j.val == m0.val + 8) = true := by
      simp only [_root_.beq_iff_eq]; omega
    simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
    have h0 : (i.val + j.val + l.val == k.val) = false := by
      simp only [_root_.beq_eq_false_iff_ne]; omega
    by_cases h8 : i.val + j.val + l.val = k.val + 8
    · have ha : (m0.val + l.val == k.val) = true := by simp only [_root_.beq_iff_eq]; omega
      simp [ha, h8, BB.one_mul]
    · have ha : (m0.val + l.val == k.val) = false := by simp only [_root_.beq_eq_false_iff_ne]; omega
      by_cases h16 : i.val + j.val + l.val = k.val + 16
      · have hb : (m0.val + l.val == k.val + 8) = true := by simp only [_root_.beq_iff_eq]; omega
        simp [ha, hb, h16]
      · have hb : (m0.val + l.val == k.val + 8) = false := by simp only [_root_.beq_eq_false_iff_ne]; omega
        simp [ha, hb, h0, h8, h16, BB.zero_mul]

theorem coeffMul_assoc_entry (k i j l : Fin 8) :
    sum8 (fun m => coeffMul k m l * coeffMul m i j) =
    sum8 (fun m => coeffMul k i m * coeffMul m j l) := by
  rw [coeffMul_left_collapse]
  have hr : (sum8 fun m => coeffMul k i m * coeffMul m j l) =
      (sum8 fun m => coeffMul k m i * coeffMul m j l) := by
    apply sum8_congr; intro m; rw [coeffMul_comm k i m]
  rw [hr, coeffMul_left_collapse]
  unfold tripleWeight
  have hsum : j.val + l.val + i.val = i.val + j.val + l.val := by omega
  rw [hsum]

def zero : EF8 := ⟨fun _ => 0⟩
def embed (x : BB) : EF8 := ⟨fun k => if k.val == 0 then x else 0⟩
def one : EF8 := embed 1
def ofNat (n : Nat) : EF8 := embed (BB.ofNat n)

def add (a b : EF8) : EF8 := ⟨fun k => a.c k + b.c k⟩
def neg (a : EF8) : EF8 := ⟨fun k => -(a.c k)⟩
def sub (a b : EF8) : EF8 := add a (neg b)

/-- Multiplication in `EF8 = BB[X] / (X^8 - 11)` via its structure tensor. -/
def mul (a b : EF8) : EF8 :=
  ⟨fun k => sum8 fun i => sum8 fun j => coeffMul k i j * a.c i * b.c j⟩

/-- Direct convolution matching Plonky3's `BinomialExtensionField<BabyBear, 8>` multiplication. -/
def mulFast (a b : EF8) : EF8 :=
  ⟨fun k =>
    sum8 fun i =>
      if h : i.val ≤ k.val then
        a.c i * b.c ⟨k.val - i.val, by omega⟩
      else
        BB.w * (a.c i * b.c ⟨8 + k.val - i.val, by omega⟩)⟩

def pow (a : EF8) : Nat → EF8
  | 0 => one
  | n + 1 => mul a (pow a n)

instance : Zero EF8 := ⟨zero⟩
instance : One EF8 := ⟨one⟩
instance : Add EF8 := ⟨add⟩
instance : Neg EF8 := ⟨neg⟩
instance : Sub EF8 := ⟨sub⟩
instance : Mul EF8 := ⟨mul⟩
instance : HPow EF8 Nat EF8 := ⟨pow⟩

theorem add_comm (a b : EF8) : a + b = b + a := by
  apply ext; intro k; exact BB.add_comm _ _

theorem add_assoc (a b c : EF8) : (a + b) + c = a + (b + c) := by
  apply ext; intro k; exact BB.add_assoc _ _ _

theorem zero_add (a : EF8) : 0 + a = a := by
  apply ext; intro k; exact BB.zero_add _

theorem add_zero (a : EF8) : a + 0 = a := by
  apply ext; intro k; exact BB.add_zero _

theorem add_neg_cancel (a : EF8) : a + (-a) = 0 := by
  apply ext; intro k; exact BB.add_neg_cancel _

theorem sub_eq_add_neg (a b : EF8) : a - b = a + (-b) := rfl

theorem sub_self (a : EF8) : a - a = 0 := add_neg_cancel a

theorem left_distrib (a b c : EF8) : a * (b + c) = a * b + a * c := by
  apply ext; intro k
  change (sum8 fun i => sum8 fun j => coeffMul k i j * a.c i * (b.c j + c.c j)) =
    (sum8 fun i => sum8 fun j => coeffMul k i j * a.c i * b.c j) +
    (sum8 fun i => sum8 fun j => coeffMul k i j * a.c i * c.c j)
  rw [← sum8_add]
  apply sum8_congr; intro i
  rw [← sum8_add]
  apply sum8_congr; intro j
  exact BB.left_distrib _ _ _

theorem right_distrib (a b c : EF8) : (a + b) * c = a * c + b * c := by
  apply ext; intro k
  change (sum8 fun i => sum8 fun j => coeffMul k i j * (a.c i + b.c i) * c.c j) =
    (sum8 fun i => sum8 fun j => coeffMul k i j * a.c i * c.c j) +
    (sum8 fun i => sum8 fun j => coeffMul k i j * b.c i * c.c j)
  rw [← sum8_add]
  apply sum8_congr; intro i
  rw [← sum8_add]
  apply sum8_congr; intro j
  rw [BB.left_distrib, BB.right_distrib]

theorem mul_comm (a b : EF8) : a * b = b * a := by
  apply ext; intro k
  change (sum8 fun i => sum8 fun j => coeffMul k i j * a.c i * b.c j) =
    (sum8 fun j => sum8 fun i => coeffMul k j i * b.c j * a.c i)
  rw [sum8_comm]
  apply sum8_congr; intro j
  apply sum8_congr; intro i
  rw [coeffMul_comm k i j, BB.mul_assoc, BB.mul_comm (a.c i) (b.c j), ← BB.mul_assoc]

theorem mul_zero (a : EF8) : a * 0 = 0 := by
  apply ext; intro k
  change (sum8 fun i => sum8 fun j => coeffMul k i j * a.c i * 0) = 0
  have h1 : ∀ i, (sum8 fun j => coeffMul k i j * a.c i * 0) = 0 := fun i => by
    rw [sum8_congr (fun j => BB.mul_zero _), sum8_zero]
  rw [sum8_congr h1, sum8_zero]

theorem zero_mul (a : EF8) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem neg_mul (a b : EF8) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← right_distrib, add_neg_cancel, zero_mul]
  have h2 : (-a) * b = -(a * b) + (a * b + (-a) * b) := by
    rw [← add_assoc, add_comm (-(a * b)), add_neg_cancel, zero_add]
  rw [h2, h, add_zero]

theorem mul_neg (a b : EF8) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : EF8) : -(-a) = a := by
  have h : -a + -(-a) = 0 := add_neg_cancel (-a)
  have h2 : -(-a) = a + (-a + -(-a)) := by
    rw [← add_assoc, add_neg_cancel, zero_add]
  rw [h2, h, add_zero]

theorem mul_assoc (a b c : EF8) : (a * b) * c = a * (b * c) := by
  apply ext; intro k
  change (sum8 fun m => sum8 fun l =>
      coeffMul k m l * (sum8 fun i => sum8 fun j => coeffMul m i j * a.c i * b.c j) * c.c l) =
    (sum8 fun i => sum8 fun m =>
      coeffMul k i m * a.c i * (sum8 fun j => sum8 fun l => coeffMul m j l * b.c j * c.c l))
  have hlhs :
      (sum8 fun m => sum8 fun l =>
        coeffMul k m l * (sum8 fun i => sum8 fun j => coeffMul m i j * a.c i * b.c j) * c.c l) =
      (sum8 fun i => sum8 fun j => sum8 fun l =>
        (sum8 fun m => coeffMul k m l * coeffMul m i j) * a.c i * b.c j * c.c l) := by
    have step1 : (sum8 fun m => sum8 fun l =>
        coeffMul k m l * (sum8 fun i => sum8 fun j => coeffMul m i j * a.c i * b.c j) * c.c l) =
        (sum8 fun m => sum8 fun i => sum8 fun j => sum8 fun l =>
          coeffMul k m l * coeffMul m i j * a.c i * b.c j * c.c l) := by
      apply sum8_congr; intro m
      have hinner : ∀ l : Fin 8,
          coeffMul k m l * (sum8 fun i => sum8 fun j => coeffMul m i j * a.c i * b.c j) * c.c l =
          (sum8 fun i => sum8 fun j => coeffMul k m l * coeffMul m i j * a.c i * b.c j * c.c l) := by
        intro l
        rw [sum8_mul_left, sum8_mul_right]
        apply sum8_congr; intro i
        rw [sum8_mul_left, sum8_mul_right]
        apply sum8_congr; intro j
        ac_rfl
      rw [sum8_congr hinner, sum8_comm]
      apply sum8_congr; intro i
      rw [sum8_comm]
    rw [step1, sum8_comm]
    apply sum8_congr; intro i
    rw [sum8_comm]
    apply sum8_congr; intro j
    rw [sum8_comm]
    apply sum8_congr; intro l
    rw [sum8_mul_right, sum8_mul_right, sum8_mul_right]
  have hrhs :
      (sum8 fun i => sum8 fun m =>
        coeffMul k i m * a.c i * (sum8 fun j => sum8 fun l => coeffMul m j l * b.c j * c.c l)) =
      (sum8 fun i => sum8 fun j => sum8 fun l =>
        (sum8 fun m => coeffMul k i m * coeffMul m j l) * a.c i * b.c j * c.c l) := by
    apply sum8_congr; intro i
    have step1 : (sum8 fun m =>
        coeffMul k i m * a.c i * (sum8 fun j => sum8 fun l => coeffMul m j l * b.c j * c.c l)) =
        (sum8 fun m => sum8 fun j => sum8 fun l =>
          coeffMul k i m * coeffMul m j l * a.c i * b.c j * c.c l) := by
      apply sum8_congr; intro m
      rw [sum8_mul_left]
      apply sum8_congr; intro j
      rw [sum8_mul_left]
      apply sum8_congr; intro l
      ac_rfl
    rw [step1, sum8_comm]
    apply sum8_congr; intro j
    rw [sum8_comm]
    apply sum8_congr; intro l
    rw [sum8_mul_right, sum8_mul_right, sum8_mul_right]
  rw [hlhs, hrhs]
  apply sum8_congr; intro i
  apply sum8_congr; intro j
  apply sum8_congr; intro l
  rw [coeffMul_assoc_entry k i j l]

theorem embed_mul (x : BB) (b : EF8) : embed x * b = ⟨fun k => x * b.c k⟩ := by
  apply ext; intro k
  change (sum8 fun i => sum8 fun j => coeffMul k i j * (embed x).c i * b.c j) = x * b.c k
  have hterm : ∀ i : Fin 8,
      (sum8 fun j => coeffMul k i j * (embed x).c i * b.c j) =
      if i.val == 0 then x * b.c k else 0 := by
    intro i
    cases hi : i.val == 0 with
    | false =>
      simp only [embed, hi, Bool.false_eq_true, ↓reduceIte, BB.mul_zero, BB.zero_mul, sum8_zero]
    | true =>
      have hi0 : i = 0 := Fin.ext (by simpa using hi)
      subst hi0
      have hj : ∀ j : Fin 8, coeffMul k 0 j * (embed x).c 0 * b.c j = if j = k then x * b.c k else 0 := by
        intro j
        have he0 : (embed x).c 0 = x := rfl
        rw [he0]
        by_cases hjk : j = k
        · subst hjk
          have hc : coeffMul j 0 j = 1 := by simp [coeffMul]
          rw [if_pos rfl, hc, BB.one_mul]
        · have hc : coeffMul k 0 j = 0 := by
            unfold coeffMul
            have hne1 : j.val ≠ k.val := fun heq => hjk (Fin.ext heq)
            have hne2 : j.val ≠ k.val + 8 := by omega
            simp [hne1, hne2]
          rw [if_neg hjk, hc, BB.zero_mul, BB.zero_mul]
      rw [sum8_congr hj, sum8_ite_eq]
      simp
  rw [sum8_congr hterm]
  simp [sum8, BB.add_zero]

theorem one_mul (a : EF8) : 1 * a = a := by
  change embed 1 * a = a
  rw [embed_mul]
  apply ext; intro k; exact BB.one_mul _

theorem mul_one (a : EF8) : a * 1 = a := by
  rw [mul_comm, one_mul]

instance : Std.Associative (· + · : EF8 → EF8 → EF8) := ⟨EF8.add_assoc⟩
instance : Std.Commutative (· + · : EF8 → EF8 → EF8) := ⟨EF8.add_comm⟩
instance : Std.Associative (· * · : EF8 → EF8 → EF8) := ⟨EF8.mul_assoc⟩
instance : Std.Commutative (· * · : EF8 → EF8 → EF8) := ⟨EF8.mul_comm⟩

theorem embed_zero : embed 0 = 0 := by
  apply ext; intro k; change (if k.val == 0 then (0 : BB) else 0) = 0; split <;> rfl

theorem embed_one : embed 1 = 1 := rfl

theorem embed_add (a b : BB) : embed (a + b) = embed a + embed b := by
  apply ext; intro k; unfold embed; change (if k.val == 0 then a + b else 0) =
    (if k.val == 0 then a else 0) + (if k.val == 0 then b else 0)
  split <;> simp [BB.zero_add]

theorem embed_neg (a : BB) : embed (-a) = -embed a := by
  apply ext; intro k; unfold embed
  change (if k.val == 0 then -a else 0) = -(if k.val == 0 then a else 0)
  split
  · rfl
  · apply BB.ext; decide

theorem embed_sub (a b : BB) : embed (a - b) = embed a - embed b := by
  rw [BB.sub_eq_add_neg, embed_add, embed_neg]; rfl

theorem embed_mul_embed (a b : BB) : embed (a * b) = embed a * embed b := by
  rw [embed_mul]
  apply ext; intro k
  change (if k.val == 0 then a * b else 0) = a * (if k.val == 0 then b else 0)
  split
  · rfl
  · exact (BB.mul_zero a).symm

theorem embed_pow (a : BB) (n : Nat) : embed (a ^ n) = (embed a) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change embed (a * a ^ n) = embed a * (embed a) ^ n
    rw [embed_mul_embed, ih]

theorem embed_inj {a b : BB} (h : embed a = embed b) : a = b := by
  have h0 := congrArg (fun x => x.c 0) h
  simpa [embed] using h0

/-- Direct Plonky3 binomial-extension convolution agrees with the tensor product. -/
theorem mulFast_eq_mul (a b : EF8) : mulFast a b = a * b := by
  apply ext; intro k
  change (sum8 fun i => if h : i.val ≤ k.val then a.c i * b.c ⟨k.val - i.val, by omega⟩
      else BB.w * (a.c i * b.c ⟨8 + k.val - i.val, by omega⟩)) =
    (sum8 fun i => sum8 fun j => coeffMul k i j * a.c i * b.c j)
  apply sum8_congr; intro i
  by_cases hik : i.val ≤ k.val
  · rw [dif_pos hik]
    let j0 : Fin 8 := ⟨k.val - i.val, by omega⟩
    have hj : ∀ j : Fin 8, coeffMul k i j * a.c i * b.c j =
        if j = j0 then a.c i * b.c j0 else 0 := by
      intro j
      by_cases hjj : j = j0
      · subst hjj
        have hc : coeffMul k i j0 = 1 := by
          unfold coeffMul; have : i.val + j0.val = k.val := by simp [j0]; omega
          simp [this]
        rw [if_pos rfl, hc, BB.one_mul]
      · have hc : coeffMul k i j = 0 := by
          unfold coeffMul
          have h1 : (i.val + j.val == k.val) = false := by
            simp only [beq_eq_false_iff_ne]
            intro heq; apply hjj; apply Fin.ext; simp [j0]; omega
          have h2 : (i.val + j.val == k.val + 8) = false := by
            simp only [beq_eq_false_iff_ne]; omega
          simp [h1, h2]
        rw [if_neg hjj, hc, BB.zero_mul, BB.zero_mul]
    rw [sum8_congr hj, sum8_ite_eq]
  · rw [dif_neg hik]
    let j0 : Fin 8 := ⟨8 + k.val - i.val, by omega⟩
    have hj : ∀ j : Fin 8, coeffMul k i j * a.c i * b.c j =
        if j = j0 then BB.w * (a.c i * b.c j0) else 0 := by
      intro j
      by_cases hjj : j = j0
      · subst hjj
        have hc : coeffMul k i j0 = BB.w := by
          unfold coeffMul
          have hval : j0.val = 8 + k.val - i.val := rfl
          have h1 : (i.val + j0.val == k.val) = false := by
            simp only [_root_.beq_eq_false_iff_ne]; omega
          have h2 : (i.val + j0.val == k.val + 8) = true := by
            simp only [_root_.beq_iff_eq]; omega
          simp [h1, h2]
        rw [if_pos rfl, hc, BB.mul_assoc]
      · have hc : coeffMul k i j = 0 := by
          unfold coeffMul
          have h1 : (i.val + j.val == k.val) = false := by
            simp only [beq_eq_false_iff_ne]; omega
          have h2 : (i.val + j.val == k.val + 8) = false := by
            simp only [beq_eq_false_iff_ne]
            intro heq; apply hjj; apply Fin.ext; simp [j0]; omega
          simp [h1, h2]
        rw [if_neg hjj, hc, BB.zero_mul, BB.zero_mul]
    rw [sum8_congr hj, sum8_ite_eq]

theorem pow_zero (a : EF8) : a ^ (0 : Nat) = 1 := rfl
theorem pow_succ (a : EF8) (n : Nat) : a ^ (n + 1) = a * (a ^ n) := rfl

theorem zero_pow {n : Nat} (hn : 0 < n) : (0 : EF8) ^ n = 0 := by
  cases n with
  | zero => omega
  | succ k => rw [pow_succ, zero_mul]

theorem sub_mul (a b c : EF8) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul]; rfl

theorem mul_sub (a b c : EF8) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg]; rfl

end EF8

/-! ## 3. Periodic Column Interpolation (including the Zero-Point Branch!) -/

def sumList (xs : List EF8) : EF8 :=
  xs.foldl (· + ·) 0

theorem sumList_nil : sumList [] = 0 := rfl

private theorem foldl_add_shift (init : EF8) (xs : List EF8) :
    xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
  induction xs generalizing init with
  | nil => simp [EF8.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (init + x), ih (0 + x), EF8.zero_add, EF8.add_assoc]

theorem sumList_cons (x : EF8) (xs : List EF8) :
    sumList (x :: xs) = x + sumList xs := by
  unfold sumList
  simp only [List.foldl_cons, EF8.zero_add]
  exact foldl_add_shift x xs

theorem sumList_mul_left (s : EF8) (xs : List EF8) :
    s * sumList xs = sumList (xs.map (fun x => s * x)) := by
  induction xs with
  | nil => simp [sumList, EF8.mul_zero]
  | cons x xs ih =>
    simp only [List.map_cons, sumList_cons, EF8.left_distrib, ih]

theorem sumList_congr {α : Type} {xs : List α} {f g : α → EF8}
    (h : ∀ x ∈ xs, f x = g x) :
    sumList (xs.map f) = sumList (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumList_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- Direct Lagrange basis weight `L_i(z) = x_i * (z^N - g^N) * inv(N * g^N) * inv(z - x_i)`
    at a point `z` outside the coset `g * H`. -/
def lagrangeWeight (z : EF8) (n : Nat) (g : BB) (x_i : BB)
    (invNGN : EF8) (invDiff : EF8) : EF8 :=
  EF8.embed x_i * (z ^ n - EF8.embed (g ^ n)) * invNGN * invDiff

/-- Exact Lagrange interpolation sum over coset points `xs` with values `vals`. -/
def lagrangeInterp (z : EF8) (n : Nat) (g : BB) (invNGN : EF8)
    (items : List (BB × BB × EF8)) : EF8 :=
  sumList (items.map fun (x_i, v_i, invDiff) =>
    lagrangeWeight z n g x_i invNGN invDiff * EF8.embed v_i)

/-- Plonky3 `interpolate_coset` adjusted-weight barycentric formula
    (`matrix/src/interpolation.rs`, lines 180-205):
    `z * (z^N - g^N) * inv(N * g^N) * ∑_i (inv(z - x_i) - inv(z)) * v_i`. -/
def adjustedBarycentricInterp (z : EF8) (n : Nat) (g : BB) (invNGN : EF8) (invZ : EF8)
    (items : List (BB × BB × EF8)) : EF8 :=
  (z * (z ^ n - EF8.embed (g ^ n)) * invNGN) *
    sumList (items.map fun (_, v_i, invDiff) => (invDiff - invZ) * EF8.embed v_i)

/-- Plonky3 `interpolate_coset` zero-point branch (`matrix/src/interpolation.rs`, lines 168-175):
    at `z = 0`, every Lagrange basis polynomial equals `1 / N`, so the evaluation is the column mean. -/
def zeroPointMeanInterp (invN : EF8) (vals : List BB) : EF8 :=
  invN * sumList (vals.map EF8.embed)

/-- Full 3-branch periodic column evaluator modeling `interpolate_coset`:
    1. On-domain (`z = x_j`): returns `embed (vals j)`.
    2. Zero-point (`z = 0`): returns `(1/N) * ∑ embed (vals i)`.
    3. Off-domain nonzero: runs the adjusted-weight barycentric formula. -/
def evalCosetThreeBranch (z : EF8) (n : Nat) (g : BB) (invN invNGN invZ : EF8)
    (items : List (BB × BB × EF8)) : EF8 :=
  match items.find? (fun (x_i, _, _) => z == EF8.embed x_i) with
  | some (_, v_i, _) => EF8.embed v_i
  | none =>
    if z == 0 then
      zeroPointMeanInterp invN (items.map fun (_, v_i, _) => v_i)
    else
      adjustedBarycentricInterp z n g invNGN invZ items

/-- Core algebraic identity justifying Plonky3's adjusted-weight trick:
    when `z * invZ = 1` and `(z - x_i) * invDiff = 1`, `z * (invDiff - invZ) = x_i * invDiff`. -/
theorem adjusted_weight_identity {z x invZ invDiff : EF8}
    (hz : z * invZ = 1) (hd : (z - x) * invDiff = 1) :
    z * (invDiff - invZ) = x * invDiff := by
  have h1 : z * invDiff - x * invDiff = 1 := by
    rw [← EF8.sub_mul]; exact hd
  have h2 : z * (invDiff - invZ) = z * invDiff - 1 := by
    rw [EF8.mul_sub, hz]
  rw [h2, ← h1]
  -- `z*d - (z*d - x*d) = x*d`
  have hcancel : ∀ a b : EF8, a - (a - b) = b := fun a b => by
    have hneg : -(a - b) = -a + b := by
      have hs : (a - b) + (-a + b) = 0 := by
        rw [EF8.sub_eq_add_neg, EF8.add_assoc, ← EF8.add_assoc (-b) (-a) b,
            EF8.add_comm (-b) (-a), EF8.add_assoc (-a), EF8.add_comm (-b) b,
            EF8.add_neg_cancel, EF8.add_zero, EF8.add_neg_cancel]
      have h3 : -a + b = -(a - b) + ((a - b) + (-a + b)) := by
        rw [← EF8.add_assoc, EF8.add_comm (-(a - b)), EF8.add_neg_cancel, EF8.zero_add]
      rw [h3, hs, EF8.add_zero]
    rw [EF8.sub_eq_add_neg, hneg, ← EF8.add_assoc, EF8.add_neg_cancel, EF8.zero_add]
  exact hcancel (z * invDiff) (x * invDiff)

/-- Branch 3 correspondence: for any nonzero off-domain point `z`, Plonky3's adjusted-weight
    barycentric interpolation equals the exact Lagrange interpolation polynomial. -/
theorem periodic_adjusted_branch_agrees {z : EF8} {n : Nat} {g : BB}
    {invNGN invZ : EF8} {items : List (BB × BB × EF8)}
    (hz : z * invZ = 1)
    (hdiffs : ∀ it ∈ items, (z - EF8.embed it.1) * it.2.2 = 1) :
    adjustedBarycentricInterp z n g invNGN invZ items =
      lagrangeInterp z n g invNGN items := by
  unfold adjustedBarycentricInterp lagrangeInterp
  rw [sumList_mul_left, List.map_map]
  apply sumList_congr
  intro ⟨x_i, v_i, invDiff⟩ hmem
  simp only [Function.comp_apply, lagrangeWeight]
  have hid := adjusted_weight_identity hz (hdiffs (x_i, v_i, invDiff) hmem)
  calc
    z * (z ^ n - EF8.embed (g ^ n)) * invNGN * ((invDiff - invZ) * EF8.embed v_i)
      = (z * (invDiff - invZ)) * ((z ^ n - EF8.embed (g ^ n)) * invNGN * EF8.embed v_i) := by ac_rfl
    _ = (EF8.embed x_i * invDiff) * ((z ^ n - EF8.embed (g ^ n)) * invNGN * EF8.embed v_i) := by rw [hid]
    _ = EF8.embed x_i * (z ^ n - EF8.embed (g ^ n)) * invNGN * invDiff * EF8.embed v_i := by ac_rfl

/-- Branch 2 (Zero-point branch) correspondence: at `z = 0`, every Lagrange basis weight on any
    coset `g * H` (`n > 0`, `g ≠ 0`) equals `1 / N`, so Plonky3's column-mean branch equals the
    exact Lagrange interpolant, whereas the unguarded adjusted-weight formula collapses to `0`. -/
theorem periodic_zero_branch_agrees {n : Nat} (hn : 0 < n) {g : BB}
    {invN invNGN : EF8} {items : List (BB × BB × EF8)}
    (hNGN : EF8.embed (g ^ n) * invNGN = invN)
    (hdiffs : ∀ it ∈ items, (0 - EF8.embed it.1) * it.2.2 = 1) :
    lagrangeInterp 0 n g invNGN items =
      zeroPointMeanInterp invN (items.map fun (_, v_i, _) => v_i) ∧
    ∀ invZ, adjustedBarycentricInterp 0 n g invNGN invZ items = 0 := by
  constructor
  · unfold lagrangeInterp zeroPointMeanInterp
    rw [sumList_mul_left, List.map_map, List.map_map]
    apply sumList_congr
    intro ⟨x_i, v_i, invDiff⟩ hmem
    dsimp only [Function.comp_apply, lagrangeWeight]
    rw [EF8.zero_pow hn]
    have hd : (-EF8.embed x_i) * invDiff = 1 := by
      have := hdiffs (x_i, v_i, invDiff) hmem
      rw [EF8.sub_eq_add_neg, EF8.zero_add] at this
      exact this
    have h0sub : (0 : EF8) - EF8.embed (g ^ n) = -EF8.embed (g ^ n) := by
      rw [EF8.sub_eq_add_neg, EF8.zero_add]
    rw [h0sub]
    have hneg_move : EF8.embed x_i * (-EF8.embed (g ^ n)) * invNGN * invDiff =
        ((-EF8.embed x_i) * invDiff) * (EF8.embed (g ^ n) * invNGN) := by
      rw [EF8.mul_neg, EF8.neg_mul, EF8.neg_mul, EF8.neg_mul, EF8.neg_mul]
      apply congrArg (fun t : EF8 => -t)
      ac_rfl
    rw [hneg_move, hd, EF8.one_mul, hNGN]
  · intro invZ
    unfold adjustedBarycentricInterp
    rw [EF8.zero_mul, EF8.zero_mul, EF8.zero_mul]

/-- Branch 1 (On-domain) correspondence: when `z` equals coset point `x_j`, the evaluator
    returns `embed v_j` directly without dividing by zero. -/
theorem periodic_ondomain_branch {n : Nat} {g x_j v_j : BB}
    {invN invNGN invZ invDiff : EF8} {rest : List (BB × BB × EF8)} :
    evalCosetThreeBranch (EF8.embed x_j) n g invN invNGN invZ ((x_j, v_j, invDiff) :: rest) =
      EF8.embed v_j := by
  simp [evalCosetThreeBranch]

/-- Periodic folding law (`commit/src/domain.rs:409-448`): for a subgroup generator `h`
    of order `N = P * k`, `(g * h^r)^k = g^k * (h^k)^(r % P)` for every row `r`. -/
theorem periodic_fold_domain_law {g h : BB} {P k r : Nat}
    (hord : (h ^ k) ^ P = 1) :
    (g * h ^ r) ^ k = g ^ k * (h ^ k) ^ (r % P) := by
  rw [BB.mul_pow, ← BB.pow_mul, Nat.mul_comm r k, BB.pow_mul]
  congr 1
  have hdm : r = P * (r / P) + r % P := (Nat.div_add_mod r P).symm
  conv => lhs; rw [hdm]
  rw [BB.pow_add, BB.pow_mul, hord]
  have hone : ∀ q : Nat, (1 : BB) ^ q = 1 := fun q => by
    induction q with
    | zero => rfl
    | succ q ih => rw [BB.pow_succ, BB.one_mul, ih]
  rw [hone, BB.one_mul]

/-! ## 4. Symbolic AIR AST vs. Concrete Ordered VerifierConstraintFolder -/

inductive SymExpr where
  | constF (c : BB)
  | mainLocal (col : Nat)
  | mainNext (col : Nat)
  | periodic (col : Nat)
  | publicVal (idx : Nat)
  | isFirstRow
  | isLastRow
  | isTransition
  | add (x y : SymExpr)
  | sub (x y : SymExpr)
  | neg (x : SymExpr)
  | mul (x y : SymExpr)
  deriving DecidableEq

structure GatedConstraint where
  sel : SymExpr
  expr : SymExpr
  deriving DecidableEq

/-- Concrete out-of-domain evaluation environment over `EF8` for both opening rows
    (`localRow` at `ζ` and `nextRow` at `g * ζ`), periodic values, selectors, and
    public values (`0..655`). -/
structure OodEnv where
  localRow : Nat → EF8
  nextRow : Nat → EF8
  periodicVals : Nat → EF8
  publicVals : Nat → BB
  isFirstRow : EF8
  isLastRow : EF8
  isTransition : EF8

def evalSym (env : OodEnv) : SymExpr → EF8
  | .constF c => EF8.embed c
  | .mainLocal col => env.localRow col
  | .mainNext col => env.nextRow col
  | .periodic col => env.periodicVals col
  | .publicVal idx => EF8.embed (env.publicVals idx)
  | .isFirstRow => env.isFirstRow
  | .isLastRow => env.isLastRow
  | .isTransition => env.isTransition
  | .add x y => evalSym env x + evalSym env y
  | .sub x y => evalSym env x - evalSym env y
  | .neg x => -(evalSym env x)
  | .mul x y => evalSym env x * evalSym env y

def evalGated (env : OodEnv) (c : GatedConstraint) : EF8 :=
  evalSym env c.sel * evalSym env c.expr

/-- Concrete Plonky3 `VerifierConstraintFolder` (`uni-stark/src/folder.rs:374-377`):
    `self.accumulator *= self.alpha; self.accumulator += x;` -/
structure VerifierFolder where
  alpha : EF8
  accumulator : EF8

def VerifierFolder.assertZero (f : VerifierFolder) (x : EF8) : VerifierFolder :=
  { f with accumulator := f.accumulator * f.alpha + x }

def runVerifierFolder (env : OodEnv) (alpha : EF8) (cs : List GatedConstraint) : EF8 :=
  (cs.foldl (fun (f : VerifierFolder) c => f.assertZero (evalGated env c))
    ({ alpha := alpha, accumulator := 0 } : VerifierFolder)).accumulator

/-- Direct Horner sum `∑_{k < m} vals[k] * α^(m - 1 - k)` of an ordered constraint list. -/
def hornerSum (alpha : EF8) : List EF8 → EF8
  | [] => 0
  | v :: vs => v * alpha ^ vs.length + hornerSum alpha vs

private theorem foldl_folder_eq (alpha init : EF8) (vals : List EF8) :
    vals.foldl (fun acc v => acc * alpha + v) init =
      init * alpha ^ vals.length + hornerSum alpha vals := by
  induction vals generalizing init with
  | nil => simp [hornerSum, EF8.pow_zero, EF8.mul_one, EF8.add_zero]
  | cons v vs ih =>
    simp only [List.foldl_cons, List.length_cons, hornerSum]
    rw [ih (init * alpha + v), EF8.right_distrib, EF8.mul_assoc, ← EF8.pow_succ,
        EF8.add_assoc]

/-- Exact equivalence between concrete ordered `VerifierConstraintFolder` accumulation
    and symbolic Horner polynomial evaluation `∑_{k} (sel_k * expr_k) * α^(m - 1 - k)`. -/
theorem folder_eq_symbolic_horner (env : OodEnv) (alpha : EF8) (cs : List GatedConstraint) :
    runVerifierFolder env alpha cs = hornerSum alpha (cs.map (evalGated env)) := by
  unfold runVerifierFolder
  have hfold : ∀ (f : VerifierFolder) (l : List GatedConstraint),
      (l.foldl (fun acc c => acc.assertZero (evalGated env c)) f).accumulator =
        (l.map (evalGated env)).foldl (fun acc v => acc * f.alpha + v) f.accumulator := by
    intro f l
    induction l generalizing f with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.foldl_cons, List.map_cons]
      exact ih (f.assertZero (evalGated env c))
  rw [hfold, foldl_folder_eq, EF8.zero_mul, EF8.zero_add]

/-- Forward direction: if a trace point satisfies every symbolic AIR constraint, then the
    concrete ordered constraint folder vanishes for every challenge `α : EF8`. -/
theorem satisfies_implies_folder_zero (env : OodEnv) (cs : List GatedConstraint)
    (hsat : ∀ c ∈ cs, evalGated env c = 0) (alpha : EF8) :
    runVerifierFolder env alpha cs = 0 := by
  rw [folder_eq_symbolic_horner]
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, hornerSum]
    rw [hsat c (by simp), EF8.zero_mul, EF8.zero_add]
    exact ih (fun c' hc' => hsat c' (by simp [hc']))

/-- Base-field evaluation environment (for any concrete trace row on the base domain `H`). -/
structure BaseRowEnv where
  localRow : Nat → BB
  nextRow : Nat → BB
  periodicVals : Nat → BB
  publicVals : Nat → BB
  isFirstRow : BB
  isLastRow : BB
  isTransition : BB

def BaseRowEnv.lift (r : BaseRowEnv) : OodEnv where
  localRow := fun col => EF8.embed (r.localRow col)
  nextRow := fun col => EF8.embed (r.nextRow col)
  periodicVals := fun col => EF8.embed (r.periodicVals col)
  publicVals := r.publicVals
  isFirstRow := EF8.embed r.isFirstRow
  isLastRow := EF8.embed r.isLastRow
  isTransition := EF8.embed r.isTransition

def evalSymBase (r : BaseRowEnv) : SymExpr → BB
  | .constF c => c
  | .mainLocal col => r.localRow col
  | .mainNext col => r.nextRow col
  | .periodic col => r.periodicVals col
  | .publicVal idx => r.publicVals idx
  | .isFirstRow => r.isFirstRow
  | .isLastRow => r.isLastRow
  | .isTransition => r.isTransition
  | .add x y => evalSymBase r x + evalSymBase r y
  | .sub x y => evalSymBase r x - evalSymBase r y
  | .neg x => -(evalSymBase r x)
  | .mul x y => evalSymBase r x * evalSymBase r y

def evalGatedBase (r : BaseRowEnv) (c : GatedConstraint) : BB :=
  evalSymBase r c.sel * evalSymBase r c.expr

theorem evalSym_lift (r : BaseRowEnv) (e : SymExpr) :
    evalSym r.lift e = EF8.embed (evalSymBase r e) := by
  induction e with
  | constF c => rfl
  | mainLocal col => rfl
  | mainNext col => rfl
  | periodic col => rfl
  | publicVal idx => rfl
  | isFirstRow => rfl
  | isLastRow => rfl
  | isTransition => rfl
  | add x y ihx ihy => simp only [evalSym, evalSymBase, ihx, ihy, EF8.embed_add]
  | sub x y ihx ihy => simp only [evalSym, evalSymBase, ihx, ihy, EF8.embed_sub]
  | neg x ihx => simp only [evalSym, evalSymBase, ihx, EF8.embed_neg]
  | mul x y ihx ihy => simp only [evalSym, evalSymBase, ihx, ihy, EF8.embed_mul_embed]

theorem evalGated_lift (r : BaseRowEnv) (c : GatedConstraint) :
    evalGated r.lift c = EF8.embed (evalGatedBase r c) := by
  simp [evalGated, evalGatedBase, evalSym_lift, EF8.embed_mul_embed]

/-- Base-field Horner sum `∑_{k} coeffs[k] * α^(m - 1 - k)`. -/
def hornerBase (alpha : BB) : List BB → BB
  | [] => 0
  | c :: cs => c * alpha ^ cs.length + hornerBase alpha cs

theorem hornerSum_embed (alpha : BB) (cs : List BB) :
    hornerSum (EF8.embed alpha) (cs.map EF8.embed) = EF8.embed (hornerBase alpha cs) := by
  induction cs with
  | nil => exact EF8.embed_zero.symm
  | cons c rest ih =>
    simp only [List.map_cons, hornerSum, hornerBase, List.length_map]
    rw [ih, ← EF8.embed_pow, ← EF8.embed_mul_embed, ← EF8.embed_add]

/-- Synthetic division quotient of `acc * X^n + P(X)` by `(X - r)`. -/
private def syntheticQuot (r : BB) (acc : BB) : List BB → List BB
  | [] => []
  | c :: cs => acc :: syntheticQuot r (acc * r + c) cs

private theorem syntheticQuot_length (r acc : BB) (cs : List BB) :
    (syntheticQuot r acc cs).length = cs.length := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c rest ih => simp [syntheticQuot, ih]

private theorem bb_cancel_sub_add (a b c : BB) : (a - b) + (b + c) = a + c := by
  rw [BB.sub_eq_add_neg, BB.add_assoc, ← BB.add_assoc (-b) b c,
      BB.add_comm (-b) b, BB.add_neg_cancel, BB.zero_add]

private theorem syntheticQuot_spec (r x : BB) (acc : BB) (l : List BB) :
    acc * x ^ l.length + hornerBase x l =
      (x - r) * hornerBase x (syntheticQuot r acc l) +
      (acc * r ^ l.length + hornerBase r l) := by
  induction l generalizing acc with
  | nil =>
    simp [hornerBase, syntheticQuot, BB.pow_zero, BB.mul_one, BB.add_zero, BB.mul_zero, BB.zero_add]
  | cons c rest ih =>
    simp only [List.length_cons, hornerBase, syntheticQuot]
    rw [syntheticQuot_length, BB.left_distrib, BB.add_assoc, ← BB.add_assoc (acc * r ^ (rest.length + 1))]
    have hr : acc * r ^ (rest.length + 1) + c * r ^ rest.length = (acc * r + c) * r ^ rest.length := by
      rw [BB.pow_succ, ← BB.mul_assoc, BB.right_distrib]
    rw [hr, ← ih (acc * r + c)]
    have hx : (x - r) * (acc * x ^ rest.length) + (acc * r + c) * x ^ rest.length =
        acc * x ^ (rest.length + 1) + c * x ^ rest.length := by
      have h1 : (x - r) * (acc * x ^ rest.length) = (acc * (x - r)) * x ^ rest.length := by ac_rfl
      rw [h1, ← BB.right_distrib]
      have hsub : acc * (x - r) = acc * x - acc * r := by
        rw [BB.sub_eq_add_neg, BB.left_distrib, BB.mul_neg]; rfl
      rw [hsub, bb_cancel_sub_add, BB.right_distrib, BB.pow_succ]
      have h2 : acc * x * x ^ rest.length = acc * (x * x ^ rest.length) := BB.mul_assoc ..
      rw [h2]
    rw [← BB.add_assoc, ← hx, BB.add_assoc]

private theorem hornerBase_factor (r x : BB) (c : BB) (rest : List BB) :
    hornerBase x (c :: rest) = (x - r) * hornerBase x (syntheticQuot r c rest) + hornerBase r (c :: rest) := by
  have h := syntheticQuot_spec r x 0 (c :: rest)
  simp only [syntheticQuot, hornerBase, BB.zero_mul, BB.zero_add] at h
  exact h

/-- If a polynomial over BabyBear of length `m ≤ p` vanishes at every `BB.ofNat k`
    for `k < m`, then every coefficient is zero. -/
theorem hornerBase_eq_zero_of_roots (cs : List BB) (hlen : cs.length ≤ p)
    (hroots : ∀ k, k < cs.length → hornerBase (BB.ofNat k) cs = 0) :
    ∀ c ∈ cs, c = 0 := by
  -- Strong induction on the length `m` of `cs`.
  suffices hgen : ∀ (m : Nat) (l : List BB), l.length = m → m ≤ p →
      (∀ k, k < m → hornerBase (BB.ofNat k) l = 0) → ∀ c ∈ l, c = 0 by
    exact hgen cs.length cs rfl hlen hroots
  intro m
  induction m with
  | zero =>
    intro l hl _ _ c hc
    cases l with
    | nil => cases hc
    | cons _ _ => simp at hl
  | succ m ih =>
    intro l hl hmp hroots
    cases l with
    | nil => simp at hl
    | cons c rest =>
      have hrest_len : rest.length = m := by simp at hl; exact hl
      let r : BB := BB.ofNat m
      have hr0 : hornerBase r (c :: rest) = 0 := hroots m (Nat.lt_succ_self m)
      let q := syntheticQuot r c rest
      have hq_len : q.length = m := by rw [syntheticQuot_length, hrest_len]
      have hq_roots : ∀ k, k < m → hornerBase (BB.ofNat k) q = 0 := by
        intro k hk
        have hfac := hornerBase_factor r (BB.ofNat k) c rest
        rw [hroots k (Nat.lt_succ_of_lt hk), hr0, BB.add_zero] at hfac
        rcases BB.no_zero_divisors hfac.symm with hdiff | hq0
        · exfalso
          have heq : BB.ofNat k = r := by
            have h1 : BB.ofNat k = (BB.ofNat k - r) + r := by
              rw [BB.sub_eq_add_neg, BB.add_assoc, BB.add_comm (-r) r, BB.add_neg_cancel, BB.add_zero]
            rw [h1, hdiff, BB.zero_add]
          have hkm : k = m := BB.ofNat_inj (by omega) (by omega) heq
          omega
        · exact hq0
      have hq_zero : ∀ y ∈ q, y = 0 := ih q hq_len (by omega) hq_roots
      have hq_all_zero : ∀ (acc : BB) (l' : List BB),
          (∀ y ∈ syntheticQuot r acc l', y = 0) →
          acc * r ^ l'.length + hornerBase r l' = 0 →
          acc = 0 ∧ ∀ y ∈ l', y = 0 := by
        intro acc l'
        induction l' generalizing acc with
        | nil =>
          intro _ hrem
          simp only [List.length_nil, hornerBase, BB.pow_zero, BB.mul_one, BB.add_zero] at hrem
          exact ⟨hrem, fun _ hy => by cases hy⟩
        | cons d ds ihd =>
          intro hq hrem
          have hacc : acc = 0 := hq acc (by simp [syntheticQuot])
          have hrem' : d * r ^ ds.length + hornerBase r ds = 0 := by
            simp only [List.length_cons, hornerBase, hacc, BB.zero_mul, BB.zero_add] at hrem
            exact hrem
          have hq' : ∀ y ∈ syntheticQuot r d ds, y = 0 := by
            intro y hy
            apply hq y
            simp only [syntheticQuot, hacc, BB.zero_mul, BB.zero_add]
            exact List.mem_cons_of_mem 0 hy
          obtain ⟨hd0, hds0⟩ := ihd d hq' hrem'
          refine ⟨hacc, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact hd0
          · exact hds0 y hmem
      have hrem0 : c * r ^ rest.length + hornerBase r rest = 0 := by
        simpa [hornerBase] using hr0
      obtain ⟨hc0, hrest0⟩ := hq_all_zero c rest hq_zero hrem0
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact hc0
      · exact hrest0 y hmem

/-- Exact algebraic equivalence (both directions!) for any base-field trace row and any
    constraint list of length `≤ p`: the trace row satisfies every exported symbolic AIR
    constraint if and only if the concrete ordered `VerifierConstraintFolder` vanishes
    for every challenge `α : EF8`. -/
theorem trace_satisfies_iff_folder_vanishes (row : BaseRowEnv) (cs : List GatedConstraint)
    (hlen : cs.length ≤ p) :
    (∀ c ∈ cs, evalGatedBase row c = 0) ↔
      (∀ alpha : EF8, runVerifierFolder row.lift alpha cs = 0) := by
  constructor
  · intro hsat alpha
    apply satisfies_implies_folder_zero
    intro c hc
    rw [evalGated_lift, hsat c hc, EF8.embed_zero]
  · intro hvan
    have hroots : ∀ k, k < (cs.map (evalGatedBase row)).length →
        hornerBase (BB.ofNat k) (cs.map (evalGatedBase row)) = 0 := by
      intro k _
      have h1 := hvan (EF8.embed (BB.ofNat k))
      rw [folder_eq_symbolic_horner] at h1
      have hmap : cs.map (evalGated row.lift) = (cs.map (evalGatedBase row)).map EF8.embed := by
        rw [List.map_map]
        apply List.map_congr_left
        intro c _
        exact evalGated_lift row c
      rw [hmap, hornerSum_embed] at h1
      exact EF8.embed_inj (h1.trans EF8.embed_zero.symm)
    have hall := hornerBase_eq_zero_of_roots (cs.map (evalGatedBase row))
      (by rw [List.length_map]; exact hlen) hroots
    intro c hc
    exact hall (evalGatedBase row c) (List.mem_map_of_mem hc)

/-- Domain-wide equivalence: a trace of `N` rows satisfies every symbolic AIR constraint on
    every row `r < N` if and only if the concrete ordered `VerifierConstraintFolder` vanishes
    on every row `r < N` for every challenge `α : EF8`. -/
theorem domain_satisfies_iff_folder_vanishes (n : Nat) (rows : Nat → BaseRowEnv)
    (cs : List GatedConstraint) (hlen : cs.length ≤ p) :
    (∀ r, r < n → ∀ c ∈ cs, evalGatedBase (rows r) c = 0) ↔
      (∀ r, r < n → ∀ alpha : EF8, runVerifierFolder (rows r).lift alpha cs = 0) := by
  constructor
  · intro h r hr
    exact (trace_satisfies_iff_folder_vanishes (rows r) cs hlen).mp (h r hr)
  · intro h r hr
    exact (trace_satisfies_iff_folder_vanishes (rows r) cs hlen).mpr (h r hr)

/-- Out-of-domain verifier quotient check (`uni-stark/src/verifier.rs:298`):
    for `ζ ∉ H` where `Z_H(ζ) * invZ = 1`, `folded * invZ = quotient` holds if and only if
    `folded = quotient * Z_H(ζ)`. -/
theorem ood_quotient_check_iff (env : OodEnv) (alpha zH invZ quotient : EF8)
    (cs : List GatedConstraint) (hinv : zH * invZ = 1) :
    runVerifierFolder env alpha cs * invZ = quotient ↔
      runVerifierFolder env alpha cs = quotient * zH := by
  constructor
  · intro h
    rw [← h, EF8.mul_assoc, EF8.mul_comm invZ zH, hinv, EF8.mul_one]
  · intro h
    rw [h, EF8.mul_assoc, hinv, EF8.mul_one]

/-- Exact public-value forwarding in order (`0..655`): converting `pubBytes` through
    the mechanically extracted `Rust.public_field` + Montgomery decode yields canonical
    BabyBear elements in exact index order `0..655`, preserved by `evalSym (.publicVal i)`. -/
def publicValsFromField (montyField : List Nat) (i : Nat) : BB :=
  BB.ofNat (montyReduce (montyField.getD i 0))

theorem public_values_forwarded_in_order (env : OodEnv) (pubBytes : List Nat)
    (hlen : pubBytes.length = 655)
    (hbytes : ∀ b ∈ pubBytes, b < 256)
    (hpub : env.publicVals = publicValsFromField (public_field pubBytes)) :
    ∀ i, (hi : i < 655) →
      evalSym env (.publicVal i) = EF8.embed (BB.ofNat (pubBytes[i]'(by omega))) := by
  intro i hi
  simp only [evalSym, hpub, publicValsFromField, public_field]
  congr 1
  have hi' : i < pubBytes.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
  simp only [Option.map_some, Option.getD_some]
  have hb : pubBytes[i] < BABYBEAR_PRIME := by
    have hlt := hbytes (pubBytes[i]) (List.getElem_mem hi')
    unfold BABYBEAR_PRIME; omega
  rw [monty_round_trip hb]

/-- Order sensitivity of `VerifierConstraintFolder`: swapping two constraints `[a, b]`
    to `[b, a]` shifts the folded result by `(a - b) * (α - 1)`. -/
theorem folder_swap_difference (env : OodEnv) (alpha : EF8) (a b : GatedConstraint) :
    runVerifierFolder env alpha [a, b] - runVerifierFolder env alpha [b, a] =
      (evalGated env a - evalGated env b) * (alpha - 1) := by
  simp only [folder_eq_symbolic_horner, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, hornerSum, EF8.pow_succ, EF8.pow_zero, EF8.mul_one, EF8.add_zero]
  let ea := evalGated env a
  let eb := evalGated env b
  change (ea * alpha + eb) - (eb * alpha + ea) = (ea - eb) * (alpha - 1)
  -- `(ea * α + eb) - (eb * α + ea) = (ea - eb) * (α - 1)`
  rw [EF8.mul_sub, EF8.sub_mul, EF8.sub_mul, EF8.mul_one, EF8.mul_one]
  -- Both sides equal `ea * α + eb + -(eb * α) + -ea`.
  have hneg_add : ∀ x y : EF8, -(x + y) = -x + -y := fun x y => by
    have hs : (x + y) + (-x + -y) = 0 := by
      rw [EF8.add_assoc, ← EF8.add_assoc y (-x) (-y), EF8.add_comm y (-x),
          EF8.add_assoc (-x) y (-y), EF8.add_neg_cancel, EF8.add_zero, EF8.add_neg_cancel]
    have h2 : -x + -y = -(x + y) + ((x + y) + (-x + -y)) := by
      rw [← EF8.add_assoc, EF8.add_comm (-(x + y)), EF8.add_neg_cancel, EF8.zero_add]
    rw [h2, hs, EF8.add_zero]
  have hneg_sub : ∀ x y : EF8, -(x - y) = -x + y := fun x y => by
    rw [EF8.sub_eq_add_neg, hneg_add, EF8.neg_neg]
  rw [EF8.sub_eq_add_neg (ea * alpha + eb), hneg_add,
      EF8.sub_eq_add_neg (ea * alpha - eb * alpha), hneg_sub,
      EF8.sub_eq_add_neg (ea * alpha)]
  ac_rfl

end Ghost.CodeProofs.Evaluator

#print axioms Ghost.CodeProofs.Evaluator.p_prime_divisors
#print axioms Ghost.CodeProofs.Evaluator.p_zero_product
#print axioms Ghost.CodeProofs.Evaluator.BB.exists_inv
#print axioms Ghost.CodeProofs.Evaluator.EF8.mul_comm
#print axioms Ghost.CodeProofs.Evaluator.EF8.mul_assoc
#print axioms Ghost.CodeProofs.Evaluator.EF8.left_distrib
#print axioms Ghost.CodeProofs.Evaluator.EF8.right_distrib
#print axioms Ghost.CodeProofs.Evaluator.EF8.embed_mul_embed
#print axioms Ghost.CodeProofs.Evaluator.EF8.embed_inj
#print axioms Ghost.CodeProofs.Evaluator.EF8.mulFast_eq_mul
#print axioms Ghost.CodeProofs.Evaluator.adjusted_weight_identity
#print axioms Ghost.CodeProofs.Evaluator.periodic_adjusted_branch_agrees
#print axioms Ghost.CodeProofs.Evaluator.periodic_zero_branch_agrees
#print axioms Ghost.CodeProofs.Evaluator.periodic_ondomain_branch
#print axioms Ghost.CodeProofs.Evaluator.periodic_fold_domain_law
#print axioms Ghost.CodeProofs.Evaluator.folder_eq_symbolic_horner
#print axioms Ghost.CodeProofs.Evaluator.satisfies_implies_folder_zero
#print axioms Ghost.CodeProofs.Evaluator.hornerBase_eq_zero_of_roots
#print axioms Ghost.CodeProofs.Evaluator.trace_satisfies_iff_folder_vanishes
#print axioms Ghost.CodeProofs.Evaluator.domain_satisfies_iff_folder_vanishes
#print axioms Ghost.CodeProofs.Evaluator.ood_quotient_check_iff
#print axioms Ghost.CodeProofs.Evaluator.public_values_forwarded_in_order
#print axioms Ghost.CodeProofs.Evaluator.folder_swap_difference

