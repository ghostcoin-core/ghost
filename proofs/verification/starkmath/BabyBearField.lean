/- BabyBear prime field (p = 2013265921 = 15 * 2^27 + 1):
   primality via Fermat's Little Theorem and Proth's criterion, field ring and
   inverse axioms, canonical byte embedding, Montgomery round-trip, quadratic
   non-residue W = 11, 2^27 primitive root of unity, and Poseidon2 S-box
   bijectivity. Zero external libraries, zero custom axioms. -/
import StarkParams

namespace Ghost.StarkMath

def p : Nat := BABYBEAR_ORDER

theorem p_eq : p = 15 * 2 ^ 27 + 1 := by decide
theorem p_pos : 0 < p := by decide
theorem p_gt_one : 1 < p := by decide
theorem p_odd : p % 2 = 1 := by decide

theorem twoAdicity : 2 ^ BABYBEAR_TWO_ADICITY ∣ p - 1 := by
  refine ⟨15, ?_⟩
  decide

/-! ### Primality and Fermat's Little Theorem -/

def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

private theorem prime_dvd_mul {q a b : Nat} (hq : IsPrime q) (h : q ∣ a * b) :
    q ∣ a ∨ q ∣ b := by
  have h1 : q ∣ Nat.gcd q a * b := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h
  rcases hq.2 (Nat.gcd q a) (Nat.gcd_dvd_left q a) with heq | heq
  · rw [heq, Nat.one_mul] at h1
    exact Or.inr h1
  · have dv := Nat.gcd_dvd_right q a
    rw [heq] at dv
    exact Or.inl dv

private theorem prime_two : IsPrime 2 := by
  refine ⟨by omega, ?_⟩
  intro d hd
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  omega

private def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => choose n k + choose n (k + 1)

private theorem choose_zero : ∀ n, choose n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

private theorem choose_eq_zero_of_lt : ∀ n k, n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [choose, choose_eq_zero_of_lt n k (by omega),
      choose_eq_zero_of_lt n (k + 1) (by omega)]

private theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [choose, choose_self n, choose_eq_zero_of_lt n (n + 1) (by omega), Nat.add_zero]

private theorem succ_mul_choose : ∀ n k, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by
    rw [choose_eq_zero_of_lt 1 (k + 2) (by omega), choose_eq_zero_of_lt 0 (k + 1) (by omega)]
    rw [Nat.mul_zero, Nat.mul_zero]
  | n + 1, 0 => by
    have h := succ_mul_choose n 0
    rw [Nat.one_mul, choose_zero, Nat.mul_one] at h
    rw [Nat.one_mul, choose_zero, Nat.mul_one]
    change choose (n + 1) 0 + choose (n + 1) 1 = n + 2
    rw [choose_zero, h]
    omega
  | n + 1, k + 1 => by
    change (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
      (n + 2) * choose (n + 1) (k + 1)
    have h1 := succ_mul_choose n k
    have h2 := succ_mul_choose n (k + 1)
    have hsplit : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    rw [Nat.mul_add, h2, Nat.add_mul (k + 1) 1, Nat.one_mul, h1]
    rw [hsplit]
    have hl : (n + 1) * choose n k + (choose n k + choose n (k + 1)) + (n + 1) * choose n (k + 1) =
        (n + 1) * (choose n k + choose n (k + 1)) + (choose n k + choose n (k + 1)) := by
      rw [Nat.mul_add]
      omega
    rw [hl, ← Nat.succ_mul]

private theorem prime_dvd_choose {q k : Nat} (hq : IsPrime q) (hk0 : 0 < k) (hkq : k < q) :
    q ∣ choose q k := by
  have hqpos : 1 ≤ q := by have := hq.1; omega
  have habs : k * choose q k = q * choose (q - 1) (k - 1) := by
    have h := succ_mul_choose (q - 1) (k - 1)
    have hqeq : q - 1 + 1 = q := by omega
    have hkeq : k - 1 + 1 = k := by omega
    rw [hqeq, hkeq] at h
    exact h
  have hdvd : q ∣ k * choose q k := ⟨choose (q - 1) (k - 1), habs⟩
  rcases prime_dvd_mul hq hdvd with hqk | hqc
  · have hle : q ≤ k := Nat.le_of_dvd hk0 hqk
    omega
  · exact hqc

private def binSum (n a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => binSum n a k + choose n k * a ^ k

private theorem binSum_succ_step (n a : Nat) :
    ∀ m, binSum (n + 1) a (m + 1) = binSum n a m * a + binSum n a (m + 1)
  | 0 => by
    simp only [binSum, choose_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.zero_mul]
  | m + 1 => by
    have ih := binSum_succ_step n a m
    change binSum (n + 1) a (m + 1) + choose (n + 1) (m + 1) * a ^ (m + 1) =
      (binSum n a m + choose n m * a ^ m) * a + (binSum n a (m + 1) + choose n (m + 1) * a ^ (m + 1))
    rw [ih]
    have hc : choose (n + 1) (m + 1) = choose n m + choose n (m + 1) := rfl
    rw [hc, Nat.add_mul, Nat.add_mul, Nat.pow_succ]
    have hmul : choose n m * (a ^ m * a) = choose n m * a ^ m * a := (Nat.mul_assoc _ _ _).symm
    rw [hmul]
    omega

private theorem pow_add_one_eq_binSum (a : Nat) :
    ∀ n, (a + 1) ^ n = binSum n a (n + 1)
  | 0 => by simp [binSum, choose]
  | n + 1 => by
    rw [Nat.pow_succ, pow_add_one_eq_binSum a n, Nat.mul_add, Nat.mul_one]
    have hstep := binSum_succ_step n a (n + 1)
    have htop : binSum n a (n + 2) = binSum n a (n + 1) := by
      change binSum n a (n + 1) + choose n (n + 1) * a ^ (n + 1) = binSum n a (n + 1)
      rw [choose_eq_zero_of_lt n (n + 1) (by omega), Nat.zero_mul, Nat.add_zero]
    rw [htop] at hstep
    exact hstep.symm

private theorem binSum_mod_prime {q : Nat} (hq : IsPrime q) (a : Nat) :
    ∀ m, 1 ≤ m → m ≤ q → binSum q a m % q = 1 % q
  | 0, hm, _ => by omega
  | 1, _, _ => by
    simp only [binSum, choose_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add]
  | m + 2, _, hm => by
    have ih := binSum_mod_prime hq a (m + 1) (by omega) (by omega)
    change (binSum q a (m + 1) + choose q (m + 1) * a ^ (m + 1)) % q = 1 % q
    have hd : q ∣ choose q (m + 1) := prime_dvd_choose hq (by omega) (by omega)
    have hd' : q ∣ choose q (m + 1) * a ^ (m + 1) := Nat.dvd_mul_right_of_dvd hd _
    rw [Nat.add_mod, ih, Nat.mod_eq_zero_of_dvd hd', Nat.add_zero, Nat.mod_mod]

private theorem fermat_pow_eq {q : Nat} (hq : IsPrime q) :
    ∀ a, (a ^ q) % q = a % q
  | 0 => by
    have hqpos : 0 < q := by have := hq.1; omega
    rw [Nat.zero_pow hqpos]
  | a + 1 => by
    rw [pow_add_one_eq_binSum a q]
    change (binSum q a q + choose q q * a ^ q) % q = (a + 1) % q
    rw [choose_self, Nat.one_mul, Nat.add_mod,
      binSum_mod_prime hq a q (by have := hq.1; omega) (Nat.le_refl q),
      fermat_pow_eq hq a, Nat.add_comm, ← Nat.add_mod]

private theorem prime_mul_cancel {q a x y : Nat} (hq : IsPrime q) (ha : a % q ≠ 0)
    (heq : (a * x) % q = (a * y) % q) : x % q = y % q := by
  have hqpos : 0 < q := by have := hq.1; omega
  have hxa : (a * (x % q)) % q = (a * (y % q)) % q := by
    calc (a * (x % q)) % q = (a % q * (x % q % q)) % q := Nat.mul_mod a (x % q) q
      _ = (a % q * (x % q)) % q := by rw [Nat.mod_mod]
      _ = (a * x) % q := (Nat.mul_mod a x q).symm
      _ = (a * y) % q := heq
      _ = (a % q * (y % q)) % q := Nat.mul_mod a y q
      _ = (a % q * (y % q % q)) % q := by rw [Nat.mod_mod]
      _ = (a * (y % q)) % q := (Nat.mul_mod a (y % q) q).symm
  have hsub : ∀ u v, u < q → v < q → u ≤ v → (a * u) % q = (a * v) % q → u = v := by
    intro u v hu hv huv hmod
    have hd : q ∣ a * v - a * u := by
      have h1 : a * u ≤ a * v := Nat.mul_le_mul_left a huv
      have h2 : (a * u + (a * v - a * u)) % q = a * u % q := by
        rw [Nat.add_sub_of_le h1, hmod]
      have h3 : ((a * u) % q + (a * v - a * u) % q) % q = (a * u) % q := by
        rw [← Nat.add_mod]; exact h2
      have hr : (a * v - a * u) % q < q := Nat.mod_lt _ hqpos
      have hu' : (a * u) % q < q := Nat.mod_lt _ hqpos
      have hz : (a * v - a * u) % q = 0 := by
        by_cases hsum : (a * u) % q + (a * v - a * u) % q < q
        · rw [Nat.mod_eq_of_lt hsum] at h3; omega
        · have hsubq : ((a * u) % q + (a * v - a * u) % q) % q =
              (a * u) % q + (a * v - a * u) % q - q := by
            have := Nat.mod_eq_sub_mod (by omega : q ≤ (a * u) % q + (a * v - a * u) % q)
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hsubq] at h3; omega
      exact Nat.dvd_of_mod_eq_zero hz
    rw [← Nat.mul_sub] at hd
    rcases prime_dvd_mul hq hd with hqa | hqd
    · exact False.elim (ha (Nat.mod_eq_zero_of_dvd hqa))
    · by_cases he : v - u = 0
      · omega
      · have hle : q ≤ v - u := Nat.le_of_dvd (by omega) hqd
        omega
  by_cases hle : x % q ≤ y % q
  · exact hsub (x % q) (y % q) (Nat.mod_lt _ hqpos) (Nat.mod_lt _ hqpos) hle hxa
  · exact (hsub (y % q) (x % q) (Nat.mod_lt _ hqpos) (Nat.mod_lt _ hqpos) (by omega) hxa.symm).symm

theorem fermat_little {q a : Nat} (hq : IsPrime q) (ha : a % q ≠ 0) :
    (a ^ (q - 1)) % q = 1 := by
  have hq2 : 2 ≤ q := hq.1
  have heq : (a * a ^ (q - 1)) % q = (a * 1) % q := by
    have hpow : a * a ^ (q - 1) = a ^ q := by
      rw [← Nat.pow_succ', show (q - 1).succ = q by omega]
    rw [hpow, Nat.mul_one]
    exact fermat_pow_eq hq a
  have hc := prime_mul_cancel hq ha heq
  rw [Nat.mod_eq_of_lt (by omega : 1 < q)] at hc
  exact hc

/-! ### Structural binary modular exponentiation (fast kernel reduction) -/

private def powFuel (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      powFuel m fuel ((base * base) % m) (exp / 2) acc'

def powMod (m a e : Nat) : Nat :=
  if m = 0 then 0 else powFuel m (Nat.log2 e + 1) (a % m) e (1 % m)

private theorem pow_mod_base (a e m : Nat) : ((a % m) ^ e) % m = (a ^ e) % m := by
  induction e with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

private theorem powFuel_spec (m : Nat) (hm : 0 < m) :
    ∀ fuel base exp acc, exp < 2 ^ fuel → acc < m →
      powFuel m fuel base exp acc = (acc * base ^ exp) % m
  | 0, base, exp, acc, hexp, hacc => by
    have h0 : exp = 0 := by
      simp only [Nat.pow_zero] at hexp; omega
    subst h0
    simp only [powFuel, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hacc]
  | fuel + 1, base, exp, acc, hexp, hacc => by
    simp only [powFuel]
    split
    · next h0 =>
      subst h0
      rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hacc]
    · next hne =>
      have hdiv_lt : exp / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hexp; omega
      have hsq : ((base * base) % m) ^ (exp / 2) % m = (base ^ (2 * (exp / 2))) % m := by
        rw [pow_mod_base, ← Nat.pow_two, ← Nat.pow_mul]
      have hexp_eq : exp = 2 * (exp / 2) + exp % 2 := (Nat.div_add_mod exp 2).symm
      split
      · next hodd =>
        have hacc' : (acc * base) % m < m := Nat.mod_lt _ hm
        rw [powFuel_spec m hm fuel ((base * base) % m) (exp / 2) ((acc * base) % m) hdiv_lt hacc']
        rw [Nat.mul_mod, Nat.mod_mod, hsq, ← Nat.mul_mod]
        have hpow : acc * base * base ^ (2 * (exp / 2)) = acc * base ^ exp := by
          conv => rhs; rw [hexp_eq, hodd, Nat.pow_add, Nat.pow_one]
          rw [Nat.mul_assoc, Nat.mul_comm base]
        rw [hpow]
      · next heven =>
        rw [powFuel_spec m hm fuel ((base * base) % m) (exp / 2) acc hdiv_lt hacc]
        rw [Nat.mul_mod, hsq, ← Nat.mul_mod]
        have hpow : 2 * (exp / 2) = exp := by omega
        rw [hpow]

private theorem lt_pow_succ_log2 (e : Nat) : e < 2 ^ (Nat.log2 e + 1) := by
  by_cases h0 : e = 0
  · subst h0; decide
  · exact (Nat.log2_lt h0).mp (Nat.lt_succ_self (Nat.log2 e))

theorem powMod_spec {m : Nat} (hm : 0 < m) (a e : Nat) : powMod m a e = (a ^ e) % m := by
  unfold powMod
  have hne : m ≠ 0 := by omega
  rw [if_neg hne]
  rw [powFuel_spec m hm (Nat.log2 e + 1) (a % m) e (1 % m) (lt_pow_succ_log2 e) (Nat.mod_lt 1 hm)]
  rw [Nat.mul_mod, Nat.mod_mod, pow_mod_base, ← Nat.mul_mod, Nat.one_mul]

private theorem powMod_lt {m : Nat} (hm : 0 < m) (a e : Nat) : powMod m a e < m := by
  rw [powMod_spec hm]; exact Nat.mod_lt _ hm

private theorem powMod_dvd {m q : Nat} (hm : 0 < m) (hq : 0 < q) (hdvd : q ∣ m) (a e : Nat) :
    powMod q a e = powMod m a e % q := by
  rw [powMod_spec hq, powMod_spec hm, Nat.mod_mod_of_dvd _ hdvd]

private theorem powMod_zero_base {m : Nat} (hm : 0 < m) {a e : Nat} (ha : a % m = 0) (he : 0 < e) :
    powMod m a e = 0 := by
  rw [powMod_spec hm, ← pow_mod_base, ha, Nat.zero_pow he, Nat.zero_mod]

private theorem powMod_add {m : Nat} (hm : 0 < m) (a x y : Nat) :
    powMod m a (x + y) = (powMod m a x * powMod m a y) % m := by
  rw [powMod_spec hm, powMod_spec hm, powMod_spec hm, Nat.pow_add, Nat.mul_mod]

private theorem powMod_mul {m : Nat} (hm : 0 < m) (a x y : Nat) :
    powMod m a (x * y) = powMod m (powMod m a x) y := by
  rw [powMod_spec hm, powMod_spec hm, powMod_spec hm, pow_mod_base, Nat.pow_mul]

private theorem powMod_one_base {m : Nat} (hm : 1 < m) (e : Nat) : powMod m 1 e = 1 := by
  rw [powMod_spec (by omega), Nat.one_pow, Nat.mod_eq_of_lt hm]

private theorem powMod_gcd {m a : Nat} (hm : 1 < m) :
    ∀ y x, powMod m a x = 1 → powMod m a y = 1 → powMod m a (Nat.gcd x y) = 1 := by
  intro y
  refine Nat.strongRecOn y (fun y ih => ?_)
  intro x hx hy
  by_cases hy0 : y = 0
  · subst hy0; simpa using hx
  · have hm0 : 0 < m := by omega
    have hlt : x % y < y := Nat.mod_lt x (by omega)
    have hrem : powMod m a (x % y) = 1 := by
      have hdiv : x = y * (x / y) + x % y := (Nat.div_add_mod x y).symm
      have h1 : powMod m a (y * (x / y)) = 1 := by
        rw [powMod_mul hm0, hy, powMod_one_base hm]
      have h2 : powMod m a x = powMod m a (x % y) := by
        conv => lhs; rw [hdiv, powMod_add hm0, h1, Nat.one_mul, Nat.mod_eq_of_lt (powMod_lt hm0 a (x % y))]
      rw [← h2, hx]
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    exact ih (x % y) hlt y hy hrem

private theorem exists_prime_dvd : ∀ n, 2 ≤ n → ∃ q, IsPrime q ∧ q ∣ n := by
  intro n
  refine Nat.strongRecOn n (fun n ih => ?_)
  intro hn
  by_cases hp : IsPrime n
  · exact ⟨n, hp, Nat.dvd_refl n⟩
  · have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n :=
      Classical.byContradiction fun hall => hp ⟨hn, fun d hd =>
        Classical.byContradiction fun hne =>
          hall ⟨d, hd, fun h1 => hne (Or.inl h1), fun hn' => hne (Or.inr hn')⟩⟩
    rcases hex with ⟨d, hd, hd1, hdn⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hdle : d ≤ n := Nat.le_of_dvd (by omega) hd
    rcases ih d (by omega) (by omega) with ⟨q, hq, hqd⟩
    exact ⟨q, hq, Nat.dvd_trans hqd hd⟩

private theorem mul_pow_two_succ (a e : Nat) : a * 2 ^ (e + 1) = 2 * (a * 2 ^ e) := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]

private theorem dvd_odd_pow2_step {a : Nat} :
    ∀ e g, 0 < e → g ∣ a * 2 ^ e → ¬ (2 ^ e ∣ g) → g ∣ a * 2 ^ (e - 1) := by
  intro e
  induction e with
  | zero => intro _ h; omega
  | succ e ih =>
    intro g _ hdvd hnot
    by_cases h2 : 2 ∣ g
    · rcases h2 with ⟨g', rfl⟩
      rcases hdvd with ⟨k, hk⟩
      rw [mul_pow_two_succ] at hk
      have hgk : 2 * (a * 2 ^ e) = 2 * (g' * k) := by
        rw [Nat.mul_assoc 2 g' k] at hk; exact hk
      have hgd : g' ∣ a * 2 ^ e := ⟨k, Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hgk⟩
      have hnot' : ¬ (2 ^ e ∣ g') := by
        intro h
        apply hnot
        rcases h with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc, ← ht]
      cases e with
      | zero =>
        exact False.elim (hnot' (Nat.one_dvd g'))
      | succ e' =>
        have hrec := ih g' (by omega) hgd hnot'
        rcases hrec with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        rw [show e' + 1 + 1 - 1 = e' + 1 from rfl, mul_pow_two_succ]
        have ht' : a * 2 ^ e' = g' * t := ht
        rw [ht', Nat.mul_assoc]
    · rcases hdvd with ⟨k, hk⟩
      rw [mul_pow_two_succ] at hk
      have h2gk : 2 ∣ g * k := ⟨a * 2 ^ e, hk.symm⟩
      rcases prime_dvd_mul prime_two h2gk with h2g | h2k
      · exact False.elim (h2 h2g)
      · rcases h2k with ⟨k', rfl⟩
        have heq : 2 * (a * 2 ^ e) = 2 * (g * k') := by
          rw [Nat.mul_comm 2 (g * k'), Nat.mul_assoc, Nat.mul_comm k' 2]
          exact hk
        refine ⟨k', ?_⟩
        rw [show e + 1 - 1 = e from rfl]
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) heq

theorem eleven_half_pow : powMod p BABYBEAR_EXT_W (15 * 2 ^ 26) = p - 1 := by decide

theorem p_prime : IsPrime p := by
  refine Classical.byContradiction fun hnot => ?_
  have hcomp : ∃ d, d ∣ p ∧ d ≠ 1 ∧ d ≠ p :=
    Classical.byContradiction fun hall => hnot ⟨by decide, fun d hd =>
      Classical.byContradiction fun hne =>
        hall ⟨d, hd, fun h1 => hne (Or.inl h1), fun hp' => hne (Or.inr hp')⟩⟩
  rcases hcomp with ⟨d, ⟨e, hde⟩, hd1, hdp⟩
  have hdpos : 0 < d := Classical.byContradiction fun h0 => by
    have : d = 0 := by omega
    rw [this, Nat.zero_mul] at hde; have := p_pos; omega
  have hepos : 0 < e := Classical.byContradiction fun h0 => by
    have : e = 0 := by omega
    rw [this, Nat.mul_zero] at hde; have := p_pos; omega
  have he1 : e ≠ 1 := fun h => by rw [h, Nat.mul_one] at hde; exact hdp hde.symm
  have hsmall : ∃ m, 2 ≤ m ∧ m ∣ p ∧ m * m ≤ p := by
    by_cases hle : d ≤ e
    · exact ⟨d, by omega, ⟨e, hde⟩, by rw [hde]; exact Nat.mul_le_mul_left d hle⟩
    · exact ⟨e, by omega, ⟨d, by rw [Nat.mul_comm]; exact hde⟩,
        by rw [hde]; exact Nat.mul_le_mul_right e (by omega)⟩
  rcases hsmall with ⟨m, hm2, hmp, hmsq⟩
  rcases exists_prime_dvd m hm2 with ⟨q, hqprime, hqm⟩
  have hqp : q ∣ p := Nat.dvd_trans hqm hmp
  have hqle : q ≤ m := Nat.le_of_dvd (by omega) hqm
  have hqsq : q * q ≤ p := Nat.le_trans (Nat.mul_le_mul hqle hqle) hmsq
  have hq_lt_2_27 : q < 2 ^ 27 := Classical.byContradiction fun hge => by
    have h1 : 2 ^ 27 * 2 ^ 27 ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
    have h2 : p < 2 ^ 27 * 2 ^ 27 := by decide
    omega
  have hq2 : 2 ≤ q := hqprime.1
  have hqpos : 0 < q := by omega
  have hhalf_mod_q : powMod q BABYBEAR_EXT_W (15 * 2 ^ 26) = (p - 1) % q := by
    rw [powMod_dvd p_pos hqpos hqp, eleven_half_pow]
  have h11_ne : BABYBEAR_EXT_W % q ≠ 0 := by
    intro h0
    have hz : powMod q BABYBEAR_EXT_W (15 * 2 ^ 26) = 0 :=
      powMod_zero_base hqpos h0 (by decide)
    rw [hz] at hhalf_mod_q
    have hd1 : q ∣ p - 1 := Nat.dvd_of_mod_eq_zero hhalf_mod_q.symm
    rcases hqp with ⟨u, hu⟩
    rcases hd1 with ⟨v, hv⟩
    have : q * (u - v) = 1 := by rw [Nat.mul_sub, ← hu, ← hv]; have := p_pos; omega
    have hq1 : q ≤ 1 := Nat.le_of_dvd (by omega) ⟨u - v, this.symm⟩
    omega
  have hfull_mod_q : powMod q BABYBEAR_EXT_W (p - 1) = 1 := by
    have hexp : p - 1 = 15 * 2 ^ 26 + 15 * 2 ^ 26 := by decide
    rw [hexp, powMod_add hqpos, hhalf_mod_q, ← Nat.mul_mod]
    have hsq : ((p - 1) * (p - 1)) % p = 1 := by decide
    have hsqq : ((p - 1) * (p - 1)) % p % q = 1 % q := by rw [hsq]
    rw [Nat.mod_mod_of_dvd _ hqp, Nat.mod_eq_of_lt (by omega : 1 < q)] at hsqq
    exact hsqq
  have hflt : powMod q BABYBEAR_EXT_W (q - 1) = 1 := by
    rw [powMod_spec hqpos]; exact fermat_little hqprime h11_ne
  have hgcd_pow : powMod q BABYBEAR_EXT_W (Nat.gcd (p - 1) (q - 1)) = 1 :=
    powMod_gcd (by omega : 1 < q) (q - 1) (p - 1) hfull_mod_q hflt
  have hg_dvd_pm1 : Nat.gcd (p - 1) (q - 1) ∣ 15 * 2 ^ 27 := by
    have heq : p - 1 = 15 * 2 ^ 27 := by decide
    rw [← heq]
    exact Nat.gcd_dvd_left (p - 1) (q - 1)
  have hg_not_2_27 : ¬ (2 ^ 27 ∣ Nat.gcd (p - 1) (q - 1)) := by
    intro hdiv
    have hqdiv : 2 ^ 27 ∣ q - 1 := Nat.dvd_trans hdiv (Nat.gcd_dvd_right (p - 1) (q - 1))
    have hle : 2 ^ 27 ≤ q - 1 := Nat.le_of_dvd (by omega) hqdiv
    omega
  have hg_dvd_half : Nat.gcd (p - 1) (q - 1) ∣ 15 * 2 ^ 26 :=
    dvd_odd_pow2_step (a := 15) 27 (Nat.gcd (p - 1) (q - 1)) (by omega)
      hg_dvd_pm1 hg_not_2_27
  rcases hg_dvd_half with ⟨t, ht⟩
  have hhalf_one : powMod q BABYBEAR_EXT_W (15 * 2 ^ 26) = 1 := by
    rw [ht, powMod_mul hqpos, hgcd_pow, powMod_one_base (by omega : 1 < q)]
  rw [hhalf_one] at hhalf_mod_q
  have hpmod : p % q = 0 := Nat.mod_eq_zero_of_dvd hqp
  have hadd : (p - 1 + 1) % q = (1 + 1) % q := by
    calc (p - 1 + 1) % q = ((p - 1) % q + 1 % q) % q := Nat.add_mod (p - 1) 1 q
      _ = (1 + 1 % q) % q := by rw [← hhalf_mod_q]
      _ = (1 % q + 1 % q) % q := by rw [Nat.mod_eq_of_lt (by omega : 1 < q)]
      _ = (1 + 1) % q := (Nat.add_mod 1 1 q).symm
  rw [Nat.sub_add_cancel (by have := p_pos; omega), hpmod] at hadd
  have hq_dvd_2 : q ∣ 2 := Nat.dvd_of_mod_eq_zero hadd.symm
  have hq_eq_2 : q = 2 := by
    have := Nat.le_of_dvd (by omega) hq_dvd_2
    omega
  rw [hq_eq_2] at hpmod
  have := p_odd
  omega

theorem zeroProduct {a b : Nat} (h : (a * b) % p = 0) :
    a % p = 0 ∨ b % p = 0 := by
  rcases prime_dvd_mul p_prime (Nat.dvd_of_mod_eq_zero h) with ha | hb
  · exact Or.inl (Nat.mod_eq_zero_of_dvd ha)
  · exact Or.inr (Nat.mod_eq_zero_of_dvd hb)

/-! ### BabyBear Field Type and Algebraic Laws -/

structure BB where
  val : Nat
  lt : val < p
deriving DecidableEq, Repr

namespace BB

def ofNat (n : Nat) : BB := ⟨n % p, Nat.mod_lt n p_pos⟩

def zero : BB := ⟨0, p_pos⟩
def one : BB := ⟨1, p_gt_one⟩
def two : BB := ⟨2, by decide⟩

def add (a b : BB) : BB := ⟨(a.val + b.val) % p, Nat.mod_lt _ p_pos⟩
def neg (a : BB) : BB := ⟨(p - a.val) % p, Nat.mod_lt _ p_pos⟩
def sub (a b : BB) : BB := add a (neg b)
def mul (a b : BB) : BB := ⟨(a.val * b.val) % p, Nat.mod_lt _ p_pos⟩
def pow (a : BB) (e : Nat) : BB := ⟨powMod p a.val e, powMod_lt p_pos a.val e⟩
def inv (a : BB) : BB := pow a (p - 2)

instance : Zero BB := ⟨zero⟩
instance : One BB := ⟨one⟩
instance : Add BB := ⟨add⟩
instance : Neg BB := ⟨neg⟩
instance : Sub BB := ⟨sub⟩
instance : Mul BB := ⟨mul⟩
instance (n : Nat) : OfNat BB n := ⟨ofNat n⟩

theorem ext {a b : BB} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

theorem val_zero : (0 : BB).val = 0 := rfl
theorem val_one : (1 : BB).val = 1 := rfl
theorem val_ofNat (n : Nat) : (ofNat n).val = n % p := rfl
theorem val_add (a b : BB) : (a + b).val = (a.val + b.val) % p := rfl
theorem val_neg (a : BB) : (-a).val = (p - a.val) % p := rfl
theorem val_mul (a b : BB) : (a * b).val = (a.val * b.val) % p := rfl
theorem val_pow (a : BB) (e : Nat) : (pow a e).val = powMod p a.val e := rfl
theorem val_pow_nat (a : BB) (e : Nat) : (pow a e).val = (a.val ^ e) % p := powMod_spec p_pos a.val e
theorem val_inv (a : BB) : (inv a).val = (a.val ^ (p - 2)) % p := powMod_spec p_pos a.val (p - 2)

theorem one_ne_zero : (1 : BB) ≠ 0 := by
  intro h; have := congrArg BB.val h; exact Nat.one_ne_zero this

theorem two_ne_zero : (1 : BB) + 1 ≠ 0 := by
  intro h; have := congrArg BB.val h; revert this; decide

theorem add_comm (a b : BB) : a + b = b + a :=
  ext (by simp only [val_add, Nat.add_comm])

theorem add_assoc (a b c : BB) : a + b + c = a + (b + c) := by
  apply ext
  calc ((a.val + b.val) % p + c.val) % p
      = ((a.val + b.val) % p % p + c.val % p) % p := Nat.add_mod _ _ _
    _ = ((a.val + b.val) % p + c.val % p) % p := by rw [Nat.mod_mod]
    _ = (a.val + b.val + c.val) % p := (Nat.add_mod _ _ _).symm
    _ = (a.val + (b.val + c.val)) % p := by rw [Nat.add_assoc]
    _ = (a.val % p + (b.val + c.val) % p) % p := Nat.add_mod _ _ _
    _ = (a.val % p + (b.val + c.val) % p % p) % p := by rw [Nat.mod_mod]
    _ = (a.val + (b.val + c.val) % p) % p := (Nat.add_mod _ _ _).symm

theorem zero_add (a : BB) : 0 + a = a :=
  ext (by simp only [val_add, val_zero, Nat.zero_add, Nat.mod_eq_of_lt a.lt])

theorem add_zero (a : BB) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : BB) : a + (-a) = 0 := by
  apply ext
  simp only [val_add, val_neg, val_zero]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le (Nat.le_of_lt a.lt), Nat.mod_self]

theorem sub_eq_add_neg (a b : BB) : a - b = a + (-b) := rfl

theorem mul_comm (a b : BB) : a * b = b * a :=
  ext (by simp only [val_mul, Nat.mul_comm])

theorem mul_assoc (a b c : BB) : a * b * c = a * (b * c) := by
  apply ext
  calc ((a.val * b.val) % p * c.val) % p
      = ((a.val * b.val) % p % p * (c.val % p)) % p := Nat.mul_mod _ _ _
    _ = ((a.val * b.val) % p * (c.val % p)) % p := by rw [Nat.mod_mod]
    _ = (a.val * b.val * c.val) % p := (Nat.mul_mod _ _ _).symm
    _ = (a.val * (b.val * c.val)) % p := by rw [Nat.mul_assoc]
    _ = (a.val % p * ((b.val * c.val) % p)) % p := Nat.mul_mod _ _ _
    _ = (a.val % p * ((b.val * c.val) % p % p)) % p := by rw [Nat.mod_mod]
    _ = (a.val * ((b.val * c.val) % p)) % p := (Nat.mul_mod _ _ _).symm

theorem one_mul (a : BB) : 1 * a = a :=
  ext (by simp only [val_mul, val_one, Nat.one_mul, Nat.mod_eq_of_lt a.lt])

theorem mul_one (a : BB) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem zero_mul (a : BB) : 0 * a = 0 :=
  ext (by simp only [val_mul, val_zero, Nat.zero_mul, Nat.zero_mod])

theorem mul_zero (a : BB) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (a b c : BB) : a * (b + c) = a * b + a * c := by
  apply ext
  simp only [val_mul, val_add]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]

theorem right_distrib (a b c : BB) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_eq_zero {a b : BB} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hv : (a.val * b.val) % p = 0 := congrArg BB.val h
  rcases zeroProduct hv with ha | hb
  · rw [Nat.mod_eq_of_lt a.lt] at ha
    exact Or.inl (ext ha)
  · rw [Nat.mod_eq_of_lt b.lt] at hb
    exact Or.inr (ext hb)

theorem mul_inv_cancel (a : BB) (ha : a ≠ 0) : a * inv a = 1 := by
  apply ext
  have hval : a.val ≠ 0 := fun h => ha (ext h)
  have hmod : a.val % p ≠ 0 := by rwa [Nat.mod_eq_of_lt a.lt]
  simp only [val_mul, val_inv, val_one]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hpow : a.val * a.val ^ (p - 2) = a.val ^ (p - 1) := by
    rw [← Nat.pow_succ', show (p - 2).succ = p - 1 by decide]
  rw [hpow]
  exact fermat_little p_prime hmod

theorem inv_mul_cancel (a : BB) (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm]; exact mul_inv_cancel a ha

theorem pow_zero (a : BB) : pow a 0 = 1 :=
  ext (by rw [val_pow_nat, Nat.pow_zero, val_one, Nat.mod_eq_of_lt p_gt_one])

theorem pow_one (a : BB) : pow a 1 = a :=
  ext (by rw [val_pow_nat, Nat.pow_one, Nat.mod_eq_of_lt a.lt])

theorem pow_add (a : BB) (m n : Nat) : pow a (m + n) = pow a m * pow a n :=
  ext (powMod_add p_pos a.val m n)

theorem pow_mul (a : BB) (m n : Nat) : pow (pow a m) n = pow a (m * n) :=
  ext (powMod_mul p_pos a.val m n).symm

theorem zero_pow {e : Nat} (he : 0 < e) : pow 0 e = 0 :=
  ext (by rw [val_pow_nat, val_zero, Nat.zero_pow he, Nat.zero_mod])

theorem one_pow (e : Nat) : pow 1 e = 1 :=
  ext (by rw [val_pow_nat, val_one, Nat.one_pow, Nat.mod_eq_of_lt p_gt_one])

theorem pow_two (a : BB) : pow a 2 = a * a := by
  rw [show (2 : Nat) = 1 + 1 from rfl, pow_add, pow_one]

/-! ### Canonical Byte Embedding, Montgomery Round-Trip & Extension Constants -/

theorem byte_lt_p {b : Nat} (hb : b < 256) : b < p := by
  have hp : 256 < p := by decide
  omega

def embedByte (b : Nat) (hb : b < 256) : BB := ⟨b, byte_lt_p hb⟩

theorem embedByte_inj {b₁ b₂ : Nat} (h₁ : b₁ < 256) (h₂ : b₂ < 256)
    (heq : embedByte b₁ h₁ = embedByte b₂ h₂) : b₁ = b₂ :=
  congrArg BB.val heq

theorem ofNat_byte_inj {b₁ b₂ : Nat} (h₁ : b₁ < 256) (h₂ : b₂ < 256)
    (heq : ofNat b₁ = ofNat b₂) : b₁ = b₂ := by
  have hv := congrArg BB.val heq
  simp only [val_ofNat, Nat.mod_eq_of_lt (byte_lt_p h₁), Nat.mod_eq_of_lt (byte_lt_p h₂)] at hv
  exact hv

def montyR : BB := ofNat (2 ^ BABYBEAR_MONTY_BITS)
def montyRInv : BB := ofNat BABYBEAR_MONTY_R_INV

theorem montyR_val : montyR.val = (2 ^ 32) % p := rfl
theorem montyR_mul_inv : montyR * montyRInv = 1 := by decide
theorem montyMu_spec : (p * BABYBEAR_MONTY_MU) % (2 ^ BABYBEAR_MONTY_BITS) = 1 := by decide

theorem monty_roundtrip (a : BB) : (a * montyR) * montyRInv = a := by
  rw [mul_assoc, montyR_mul_inv, mul_one]

theorem monty_from_roundtrip (a : BB) : (a * montyRInv) * montyR = a := by
  rw [mul_assoc, mul_comm montyRInv montyR, montyR_mul_inv, mul_one]

theorem monty_mul_compat (a b : BB) :
    ((a * montyR) * (b * montyR)) * montyRInv = (a * b) * montyR := by
  calc ((a * montyR) * (b * montyR)) * montyRInv
      = (a * montyR) * ((b * montyR) * montyRInv) := mul_assoc _ _ _
    _ = (a * montyR) * (b * (montyR * montyRInv)) := by rw [mul_assoc b montyR montyRInv]
    _ = (a * montyR) * b := by rw [montyR_mul_inv, mul_one]
    _ = a * (montyR * b) := mul_assoc _ _ _
    _ = a * (b * montyR) := by rw [mul_comm montyR b]
    _ = (a * b) * montyR := (mul_assoc _ _ _).symm

def W : BB := ofNat BABYBEAR_EXT_W

private theorem not_square_of_euler {c : BB} (hpow : pow c (15 * 2 ^ 26) = -1) :
    ∀ x : BB, x * x ≠ c := by
  intro x hx
  have hcne : c ≠ 0 := by
    intro h0; subst h0
    rw [zero_pow (by decide)] at hpow
    have hval := congrArg BB.val hpow
    revert hval; decide
  have hxne : x ≠ 0 := by
    intro h0; subst h0; rw [zero_mul] at hx; exact hcne hx.symm
  have hmod : x.val % p ≠ 0 := by
    rw [Nat.mod_eq_of_lt x.lt]; exact fun h => hxne (ext h)
  have h1 : pow (x * x) (15 * 2 ^ 26) = -1 := by rw [hx, hpow]
  rw [← pow_two, pow_mul] at h1
  have hexp : 2 * (15 * 2 ^ 26) = p - 1 := by decide
  rw [hexp] at h1
  have hflt : pow x (p - 1) = 1 :=
    ext (by rw [val_pow_nat, val_one]; exact fermat_little p_prime hmod)
  rw [hflt] at h1
  have hval := congrArg BB.val h1
  revert hval; decide

theorem w_non_residue : ∀ x : BB, x * x ≠ W :=
  not_square_of_euler (by decide)

theorem neg_w_non_residue : ∀ x : BB, x * x ≠ -W :=
  not_square_of_euler (by decide)

theorem twoAdicGen_order :
    pow (ofNat BABYBEAR_TWO_ADIC_GEN) (2 ^ 26) = -1 ∧
    pow (ofNat BABYBEAR_TWO_ADIC_GEN) (2 ^ 27) = 1 := by
  decide

theorem sbox7_bijective (x : BB) : pow (pow x 7) BABYBEAR_SBOX7_INV_EXP = x := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow (by omega), zero_pow (by decide)]
  · have hmod : x.val % p ≠ 0 := by
      rw [Nat.mod_eq_of_lt x.lt]; exact fun h => hx (ext h)
    rw [pow_mul]
    have hexp : 7 * BABYBEAR_SBOX7_INV_EXP = (p - 1) * 6 + 1 := by decide
    rw [hexp, pow_add, pow_one, ← pow_mul]
    have hflt : pow x (p - 1) = 1 := ext (by rw [val_pow_nat, val_one]; exact fermat_little p_prime hmod)
    rw [hflt, one_pow, one_mul]

end BB

#print axioms p_eq
#print axioms twoAdicity
#print axioms p_prime
#print axioms fermat_little
#print axioms zeroProduct
#print axioms BB.add_comm
#print axioms BB.add_assoc
#print axioms BB.add_neg_cancel
#print axioms BB.mul_comm
#print axioms BB.mul_assoc
#print axioms BB.left_distrib
#print axioms BB.mul_one
#print axioms BB.mul_inv_cancel
#print axioms BB.mul_eq_zero
#print axioms BB.byte_lt_p
#print axioms BB.embedByte_inj
#print axioms BB.ofNat_byte_inj
#print axioms BB.montyR_mul_inv
#print axioms BB.montyMu_spec
#print axioms BB.monty_roundtrip
#print axioms BB.monty_mul_compat
#print axioms BB.w_non_residue
#print axioms BB.neg_w_non_residue
#print axioms BB.twoAdicGen_order
#print axioms BB.sbox7_bijective

end Ghost.StarkMath
