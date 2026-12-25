/- BabyBear prime field arithmetic, boolean bit-packing, 96-bit limb conservation,
   32-byte big-endian subtraction/borrow chains, and Keccak theta parity laws. -/
import CircuitLayout

namespace Ghost.Circuits

-- Primality of BabyBear modulus = 2013265921 = 15 * 2^27 + 1.
-- 45058^2 = 2030223364 > 2013265921, so checking divisors in [2, 45058) suffices.
private def noDivisorIn (start : Nat) : Nat → Bool
  | 0 => decide (modulus % start ≠ 0)
  | n + 1 => noDivisorIn start n && noDivisorIn (start + 2 ^ n) n

private theorem rangeA : noDivisorIn 2 14 = true := by decide +kernel
private theorem rangeB : noDivisorIn 16386 14 = true := by decide +kernel
private theorem rangeC : noDivisorIn 32770 13 = true := by decide +kernel
private theorem rangeD : noDivisorIn 40962 12 = true := by decide +kernel

private theorem noDivisorIn_spec {n start d : Nat} (h : noDivisorIn start n = true)
    (lo : start ≤ d) (hi : d < start + 2 ^ n) : modulus % d ≠ 0 := by
  induction n generalizing start with
  | zero =>
    simp only [Nat.pow_zero] at hi
    have eq : start = d := by omega
    simpa [noDivisorIn, eq] using h
  | succ n ih =>
    simp only [noDivisorIn, Bool.and_eq_true] at h
    rw [Nat.pow_succ] at hi
    by_cases mid : d < start + 2 ^ n
    · exact ih h.left lo mid
    · exact ih h.right (by omega) (by omega)

private theorem modulus_divisor {d : Nat} (h : d ∣ modulus) : d = 1 ∨ d = modulus := by
  have large : ∀ a, a ∣ modulus → 2 ≤ a → 45058 ≤ a := by
    intro a ha two
    have hz := Nat.mod_eq_zero_of_dvd ha
    by_cases a1 : a < 16386
    · exact False.elim (noDivisorIn_spec rangeA two a1 hz)
    by_cases a2 : a < 32770
    · exact False.elim (noDivisorIn_spec rangeB (by omega) a2 hz)
    by_cases a3 : a < 40962
    · exact False.elim (noDivisorIn_spec rangeC (by omega) a3 hz)
    by_cases a4 : a < 45058
    · exact False.elim (noDivisorIn_spec rangeD (by omega) a4 hz)
    · omega
  obtain ⟨e, he⟩ := h
  by_cases hd : d = 1
  · exact Or.inl hd
  by_cases he1 : e = 1
  · rw [he1, Nat.mul_one] at he
    exact Or.inr he.symm
  have pos1 := Nat.pos_of_mul_pos_left (show 0 < d * e from he ▸ (by decide : 0 < modulus))
  have pos2 := Nat.pos_of_mul_pos_right (show 0 < d * e from he ▸ (by decide : 0 < modulus))
  have hlarge := Nat.mul_le_mul (large d ⟨e, he⟩ (by omega))
    (large e ⟨d, he.trans (Nat.mul_comm d e)⟩ (by omega))
  rw [← he] at hlarge
  unfold modulus at hlarge
  omega

theorem zeroProduct {a b : Nat} (h : (a * b) % modulus = 0) :
    a % modulus = 0 ∨ b % modulus = 0 := by
  have hh : modulus ∣ Nat.gcd modulus a * b :=
    Nat.dvd_gcd_mul_iff_dvd_mul.mpr (Nat.dvd_of_mod_eq_zero h)
  rcases modulus_divisor (Nat.gcd_dvd_left modulus a) with eq | eq
  · rw [eq, Nat.one_mul] at hh
    exact Or.inr (Nat.mod_eq_zero_of_dvd hh)
  · have dv := Nat.gcd_dvd_right modulus a
    rw [eq] at dv
    exact Or.inl (Nat.mod_eq_zero_of_dvd dv)

-- Canonical field operations represented on Nat.
def fAdd (a b : Nat) : Nat := (a + b) % modulus
def fSub (a b : Nat) : Nat := (a + (modulus - b % modulus)) % modulus
def fMul (a b : Nat) : Nat := (a * b) % modulus
def isBit (x : Nat) : Prop := (x * (x + (modulus - 1))) % modulus = 0

theorem asBit {x : Nat} (hx : x < modulus) (hb : isBit x) : x = 0 ∨ x = 1 := by
  have hz := zeroProduct hb
  unfold modulus at *
  omega

theorem isBit_zero : isBit 0 := by unfold isBit modulus; decide
theorem isBit_one : isBit 1 := by unfold isBit modulus; decide

theorem fSub_eq_zero_iff {a b : Nat} (ha : a < modulus) (hb : b < modulus) :
    fSub a b = 0 ↔ a = b := by
  unfold fSub modulus at *
  rw [Nat.mod_eq_of_lt hb]
  omega

theorem mod_eq_of_lt_modulus {a b : Nat} (ha : a < modulus) (hb : b < modulus)
    (h : a % modulus = b % modulus) : a = b := by
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

-- Boolean bit operators matching Plonky3's algebraic generalizations.
def bitXor (a b : Nat) : Nat := a + b - 2 * (a * b)
def bitXor3 (a b c : Nat) : Nat := bitXor (bitXor a b) c
def bitAndn (a b : Nat) : Nat := (1 - a) * b
def bitXor5 (b0 b1 b2 b3 b4 : Nat) : Nat :=
  bitXor (bitXor (bitXor (bitXor b0 b1) b2) b3) b4

theorem bitXor_le_one {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : bitXor a b ≤ 1 := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> decide

theorem bitXor3_le_one {a b c : Nat} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    bitXor3 a b c ≤ 1 :=
  bitXor_le_one (bitXor_le_one ha hb) hc

theorem bitAndn_le_one {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : bitAndn a b ≤ 1 := by
  unfold bitAndn
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp <;> omega

theorem bitXor5_le_one {b0 b1 b2 b3 b4 : Nat}
    (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1) :
    bitXor5 b0 b1 b2 b3 b4 ≤ 1 :=
  bitXor_le_one (bitXor_le_one (bitXor_le_one (bitXor_le_one h0 h1) h2) h3) h4

theorem bitXor_comm {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : bitXor a b = bitXor b a := by
  unfold bitXor
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> rfl

theorem bitXor_assoc {a b c : Nat} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    bitXor (bitXor a b) c = bitXor a (bitXor b c) := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> rfl

theorem bitXor_self {a : Nat} (ha : a ≤ 1) : bitXor a a = 0 := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> rfl

theorem bitXor_zero_left {a : Nat} (ha : a ≤ 1) : bitXor 0 a = a := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> rfl

theorem bitXor_zero_right {a : Nat} (ha : a ≤ 1) : bitXor a 0 = a := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> rfl

theorem bitXor_cancel_right {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    bitXor (bitXor a b) b = a := by
  rw [bitXor_assoc ha hb hb, bitXor_self hb, bitXor_zero_right ha]

theorem bitXor_cancel_left {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    bitXor a (bitXor a b) = b := by
  rw [← bitXor_assoc ha ha hb, bitXor_self ha, bitXor_zero_left hb]

-- Exact identity: XORing a common mask `m` into all 5 bits of a Keccak column
-- flips the 5-way XOR by `m` (since 5 is odd).
theorem bitXor5_shift {b0 b1 b2 b3 b4 m : Nat}
    (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1) (hm : m ≤ 1) :
    bitXor5 (bitXor b0 m) (bitXor b1 m) (bitXor b2 m) (bitXor b3 m) (bitXor b4 m) =
      bitXor (bitXor5 b0 b1 b2 b3 b4) m := by
  rcases (show b0 = 0 ∨ b0 = 1 by omega) with rfl | rfl <;>
  rcases (show b1 = 0 ∨ b1 = 1 by omega) with rfl | rfl <;>
  rcases (show b2 = 0 ∨ b2 = 1 by omega) with rfl | rfl <;>
  rcases (show b3 = 0 ∨ b3 = 1 by omega) with rfl | rfl <;>
  rcases (show b4 = 0 ∨ b4 = 1 by omega) with rfl | rfl <;>
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> rfl

-- Field-polynomial XOR matches `bitXor` on `{0, 1}`.
def polyXor (a b : Nat) : Nat := fSub (fAdd a b) (fMul 2 (fMul a b))

theorem polyXor_eq_bitXor {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    polyXor a b = bitXor a b := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> decide

-- Plonky3 theta parity cubic:
-- `diff * (diff - 2) * (diff - 4) = 0 (mod p)` where `diff = (∑_{y=0}^4 a'_y) - c'`
-- uniquely forces `c' = bitXor5 a'_0 a'_1 a'_2 a'_3 a'_4`.
def thetaParityCubic (b0 b1 b2 b3 b4 cp : Nat) : Nat :=
  let d := fSub (b0 + b1 + b2 + b3 + b4) cp
  fMul (fMul d (fSub d 2)) (fSub d 4)

theorem bitXor5_eq_mod2 {b0 b1 b2 b3 b4 : Nat}
    (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1) :
    bitXor5 b0 b1 b2 b3 b4 = (b0 + b1 + b2 + b3 + b4) % 2 := by
  rcases (show b0 = 0 ∨ b0 = 1 by omega) with rfl | rfl <;>
  rcases (show b1 = 0 ∨ b1 = 1 by omega) with rfl | rfl <;>
  rcases (show b2 = 0 ∨ b2 = 1 by omega) with rfl | rfl <;>
  rcases (show b3 = 0 ∨ b3 = 1 by omega) with rfl | rfl <;>
  rcases (show b4 = 0 ∨ b4 = 1 by omega) with rfl | rfl <;> decide

theorem fSub_lt (a b : Nat) : fSub a b < modulus :=
  Nat.mod_lt _ (by unfold modulus; decide)

theorem zeroProduct3 {a b c : Nat} (h : (a * b % modulus * c) % modulus = 0) :
    a % modulus = 0 ∨ b % modulus = 0 ∨ c % modulus = 0 := by
  rcases zeroProduct h with hab | hc
  · rw [Nat.mod_mod] at hab
    rcases zeroProduct hab with ha | hb
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr hc)

theorem thetaParity_sound {b0 b1 b2 b3 b4 cp : Nat}
    (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1) (hcp : cp ≤ 1)
    (hcubic : thetaParityCubic b0 b1 b2 b3 b4 cp = 0) :
    cp = bitXor5 b0 b1 b2 b3 b4 := by
  let s := b0 + b1 + b2 + b3 + b4
  have hs : s ≤ 5 := by omega
  let d := fSub s cp
  have hd_lt : d < modulus := fSub_lt s cp
  have hcubic' : (d * fSub d 2 % modulus * fSub d 4) % modulus = 0 := by
    simpa [thetaParityCubic, fMul, d, s] using hcubic
  have hfac : d = 0 ∨ d = 2 ∨ d = 4 := by
    rcases zeroProduct3 hcubic' with h0' | h2' | h4'
    · left
      rwa [Nat.mod_eq_of_lt hd_lt] at h0'
    · right; left
      rw [Nat.mod_eq_of_lt (fSub_lt d 2)] at h2'
      exact (fSub_eq_zero_iff hd_lt (by unfold modulus; decide)).mp h2'
    · right; right
      rw [Nat.mod_eq_of_lt (fSub_lt d 4)] at h4'
      exact (fSub_eq_zero_iff hd_lt (by unfold modulus; decide)).mp h4'
  have hd_val : d = (s + (modulus - cp)) % modulus := by
    simp only [d, fSub]
    rw [Nat.mod_eq_of_lt (show cp < modulus by unfold modulus; omega)]
  rw [bitXor5_eq_mod2 h0 h1 h2 h3 h4]
  change cp = s % 2
  unfold modulus at hd_val
  omega

theorem thetaParity_complete {b0 b1 b2 b3 b4 : Nat}
    (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1) :
    thetaParityCubic b0 b1 b2 b3 b4 (bitXor5 b0 b1 b2 b3 b4) = 0 := by
  rcases (show b0 = 0 ∨ b0 = 1 by omega) with rfl | rfl <;>
  rcases (show b1 = 0 ∨ b1 = 1 by omega) with rfl | rfl <;>
  rcases (show b2 = 0 ∨ b2 = 1 by omega) with rfl | rfl <;>
  rcases (show b3 = 0 ∨ b3 = 1 by omega) with rfl | rfl <;>
  rcases (show b4 = 0 ∨ b4 = 1 by omega) with rfl | rfl <;> decide

-- Little-endian bit packing: `packBits f n = ∑_{i < n} f(i) * 2^i`.
def packBits (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => packBits f n + f n * 2 ^ n

theorem packBits_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i = g i) :
    packBits f n = packBits g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [packBits]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem packBits_lt {f : Nat → Nat} {n : Nat} (h : ∀ i < n, f i ≤ 1) :
    packBits f n < 2 ^ n := by
  induction n with
  | zero => simp [packBits]
  | succ n ih =>
    simp only [packBits, Nat.pow_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    have h3 : f n * 2 ^ n ≤ 2 ^ n := by
      rcases (show f n = 0 ∨ f n = 1 by omega) with eq | eq <;> simp [eq]
    omega

theorem packBits_bit {f : Nat → Nat} {n i : Nat} (hb : ∀ k < n, f k ≤ 1) (hi : i < n) :
    (packBits f n / 2 ^ i) % 2 = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [packBits]
    by_cases hlt : i < n
    · have hpow : 2 ^ n = 2 ^ i * (2 * 2 ^ (n - i - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]
        congr 1; omega
      have hdiv : (packBits f n + f n * 2 ^ n) / 2 ^ i =
          packBits f n / 2 ^ i + f n * (2 * 2 ^ (n - i - 1)) := by
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (f n) (2 ^ i), Nat.mul_assoc]
        exact Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))
      rw [hdiv]
      have hmod : (packBits f n / 2 ^ i + f n * (2 * 2 ^ (n - i - 1))) % 2 =
          (packBits f n / 2 ^ i) % 2 := by
        have : f n * (2 * 2 ^ (n - i - 1)) = 2 * (f n * 2 ^ (n - i - 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (f n) 2, Nat.mul_assoc]
        rw [this, Nat.add_mul_mod_self_left]
      rw [hmod]
      exact ih (fun k hk => hb k (by omega)) hlt
    · have heq : i = n := by omega
      subst heq
      have hsmall : packBits f i < 2 ^ i := packBits_lt (fun k hk => hb k (by omega))
      have hdiv : (packBits f i + f i * 2 ^ i) / 2 ^ i = f i := by
        rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hsmall, Nat.zero_add]
      rw [hdiv]
      have hfi := hb i (by omega)
      omega

theorem packBits_inj {f g : Nat → Nat} {n : Nat}
    (hf : ∀ i < n, f i ≤ 1) (hg : ∀ i < n, g i ≤ 1)
    (heq : packBits f n = packBits g n) : ∀ i < n, f i = g i := by
  intro i hi
  rw [← packBits_bit hf hi, ← packBits_bit hg hi, heq]

theorem packBits_mod_inj {f g : Nat → Nat} {n : Nat}
    (hn : 2 ^ n ≤ modulus)
    (hf : ∀ i < n, f i ≤ 1) (hg : ∀ i < n, g i ≤ 1)
    (heq : packBits f n % modulus = packBits g n % modulus) : ∀ i < n, f i = g i := by
  have h1 : packBits f n < modulus := Nat.lt_of_lt_of_le (packBits_lt hf) hn
  have h2 : packBits g n < modulus := Nat.lt_of_lt_of_le (packBits_lt hg) hn
  exact packBits_inj hf hg (mod_eq_of_lt_modulus h1 h2 heq)

theorem packBits_split (f : Nat → Nat) (a b : Nat) :
    packBits f (a + b) = packBits f a + 2 ^ a * packBits (fun k => f (a + k)) b := by
  induction b with
  | zero => simp [packBits]
  | succ b ih =>
    rw [← Nat.add_assoc, packBits, ih, packBits, Nat.mul_add, Nat.add_assoc]
    congr 1
    rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm (f (a + b)) (2 ^ a), Nat.mul_assoc]

theorem packBits_extract_bit {v n : Nat} (hv : v < 2 ^ n) :
    packBits (fun i => (v / 2 ^ i) % 2) n = v := by
  induction n generalizing v with
  | zero =>
    simp [packBits] at hv ⊢
    omega
  | succ n ih =>
    simp only [packBits]
    have hdiv : v / 2 ^ n ≤ 1 := by
      rw [Nat.pow_succ] at hv
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    have hlow : v % 2 ^ n < 2 ^ n := Nat.mod_lt v (Nat.pow_pos (by decide))
    have hcongr : packBits (fun i => (v / 2 ^ i) % 2) n =
        packBits (fun i => ((v % 2 ^ n) / 2 ^ i) % 2) n := by
      apply packBits_congr
      intro i hi
      have hpow : 2 ^ n = 2 ^ i * (2 * 2 ^ (n - i - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]
        congr 1; omega
      have hsplit : v = v % 2 ^ n + (v / 2 ^ n) * 2 ^ n := by
        have := Nat.div_add_mod v (2 ^ n)
        rw [Nat.mul_comm] at this
        omega
      have hterm : (v / 2 ^ n) * 2 ^ n = 2 ^ i * ((v / 2 ^ n) * (2 * 2 ^ (n - i - 1))) := by
        calc (v / 2 ^ n) * 2 ^ n
            = (v / 2 ^ n) * (2 ^ i * (2 * 2 ^ (n - i - 1))) := congrArg ((v / 2 ^ n) * ·) hpow
          _ = 2 ^ i * ((v / 2 ^ n) * (2 * 2 ^ (n - i - 1))) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (v / 2 ^ n) (2 ^ i), Nat.mul_assoc]
      have hv_div : v / 2 ^ i = v % 2 ^ n / 2 ^ i + (v / 2 ^ n) * (2 * 2 ^ (n - i - 1)) := by
        calc v / 2 ^ i
            = (v % 2 ^ n + (v / 2 ^ n) * 2 ^ n) / 2 ^ i := by rw [← hsplit]
          _ = (v % 2 ^ n + 2 ^ i * ((v / 2 ^ n) * (2 * 2 ^ (n - i - 1)))) / 2 ^ i := by rw [hterm]
          _ = v % 2 ^ n / 2 ^ i + (v / 2 ^ n) * (2 * 2 ^ (n - i - 1)) :=
                Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))
      rw [hv_div]
      have : (v / 2 ^ n) * (2 * 2 ^ (n - i - 1)) = 2 * ((v / 2 ^ n) * 2 ^ (n - i - 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (v / 2 ^ n) 2, Nat.mul_assoc]
      rw [this, Nat.add_mul_mod_self_left]
    rw [hcongr, ih hlow, Nat.mod_eq_of_lt (by omega : v / 2 ^ n < 2)]
    have := Nat.div_add_mod v (2 ^ n)
    rw [Nat.mul_comm] at this
    omega

def packByte (f : Nat → Nat) : Nat := packBits f 8
def packLimb (f : Nat → Nat) : Nat := packBits f 16
def pairLE (lo hi : Nat) : Nat := lo + 256 * hi

theorem packByte_lt {f : Nat → Nat} (h : ∀ k < 8, f k ≤ 1) : packByte f < 256 :=
  packBits_lt h

theorem packLimb_lt {f : Nat → Nat} (h : ∀ k < 16, f k ≤ 1) : packLimb f < 65536 :=
  packBits_lt h

theorem packLimb_eq_pairLE (f : Nat → Nat) :
    packLimb f = pairLE (packByte f) (packByte (fun k => f (8 + k))) := by
  unfold packLimb packByte pairLE
  simpa using packBits_split f 8 8

theorem pairLE_inj {lo₁ hi₁ lo₂ hi₂ : Nat}
    (hlo₁ : lo₁ < 256) (hhi₁ : hi₁ < 256) (hlo₂ : lo₂ < 256) (hhi₂ : hi₂ < 256)
    (heq : pairLE lo₁ hi₁ % modulus = pairLE lo₂ hi₂ % modulus) :
    lo₁ = lo₂ ∧ hi₁ = hi₂ := by
  unfold pairLE modulus at heq
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
  omega

-- Big-endian byte reading and 96-bit amount arithmetic.
def readBE (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => readBE w n * 256 + w n

theorem readBE_congr {w₁ w₂ : Nat → Nat} {n : Nat} (h : ∀ i < n, w₁ i = w₂ i) :
    readBE w₁ n = readBE w₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [readBE]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem readBE_lt {w : Nat → Nat} {n : Nat} (h : ∀ i < n, w i < 256) :
    readBE w n < 256 ^ n := by
  induction n with
  | zero => simp [readBE]
  | succ n ih =>
    simp only [readBE, Nat.pow_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

theorem readBE_eq_zero_iff {w : Nat → Nat} {n : Nat} (h : ∀ i < n, w i < 256) :
    readBE w n = 0 ↔ ∀ i < n, w i = 0 := by
  induction n with
  | zero => simp [readBE]
  | succ n ih =>
    constructor
    · intro hz i hi
      simp only [readBE] at hz
      have h1 : readBE w n = 0 := by omega
      have h2 : w n = 0 := by omega
      by_cases hlt : i < n
      · exact (ih (fun j hj => h j (by omega))).mp h1 i hlt
      · have : i = n := by omega
        subst this; exact h2
    · intro hall
      simp only [readBE]
      rw [(ih (fun j hj => h j (by omega))).mpr (fun j hj => hall j (by omega)), hall n (by omega)]

def amount96 (w : Nat → Nat) : Nat := readBE w 32

def validAmountWord (w : Nat → Nat) : Prop :=
  (∀ i < 20, w i = 0) ∧ (∀ i < 32, w i < 256)

def amountLimb (w : Nat → Nat) (j : Nat) : Nat :=
  w (30 - 2 * j) * 256 + w (31 - 2 * j)

theorem amountLimb_lt {w : Nat → Nat} (hw : validAmountWord w) {j : Nat} (hj : j < 6) :
    amountLimb w j < 65536 := by
  have h1 := hw.2 (30 - 2 * j) (by omega)
  have h2 := hw.2 (31 - 2 * j) (by omega)
  unfold amountLimb; omega

theorem amount96_limbs {w : Nat → Nat} (hw : validAmountWord w) :
    amount96 w = amountLimb w 0 + 65536 * (amountLimb w 1 + 65536 * (amountLimb w 2 +
      65536 * (amountLimb w 3 + 65536 * (amountLimb w 4 + 65536 * amountLimb w 5)))) := by
  have hzero : ∀ n ≤ 20, readBE w n = 0 := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih => rw [readBE, ih (by omega), hw.1 n (by omega)]
  have h20 := hzero 20 (by decide)
  simp [amount96, readBE, amountLimb] at h20 ⊢
  omega

theorem amount96_lt {w : Nat → Nat} (hw : validAmountWord w) : amount96 w < 2 ^ 96 := by
  have h0 := amountLimb_lt hw (j := 0) (by decide)
  have h1 := amountLimb_lt hw (j := 1) (by decide)
  have h2 := amountLimb_lt hw (j := 2) (by decide)
  have h3 := amountLimb_lt hw (j := 3) (by decide)
  have h4 := amountLimb_lt hw (j := 4) (by decide)
  have h5 := amountLimb_lt hw (j := 5) (by decide)
  rw [amount96_limbs hw]
  omega

theorem conservation_nat_sound
    {v out rem fee c : Nat → Nat}
    (hv : validAmountWord v) (ho : validAmountWord out)
    (hr : validAmountWord rem) (hf : validAmountWord fee)
    (hc0 : c 0 = 0) (hc6 : c 6 = 0) (hcb : ∀ j ≤ 6, c j ≤ 2)
    (hstep : ∀ j < 6,
      (amountLimb out j + amountLimb rem j + amountLimb fee j + c j) % modulus =
      (amountLimb v j + 65536 * c (j + 1)) % modulus) :
    amount96 v < 2 ^ 96 ∧ amount96 out < 2 ^ 96 ∧ amount96 rem < 2 ^ 96 ∧ amount96 fee < 2 ^ 96 ∧
    amount96 v = amount96 out + amount96 rem + amount96 fee := by
  have exact : ∀ j < 6,
      amountLimb out j + amountLimb rem j + amountLimb fee j + c j =
      amountLimb v j + 65536 * c (j + 1) := by
    intro j hj
    have e := hstep j hj
    have h1 := amountLimb_lt ho hj
    have h2 := amountLimb_lt hr hj
    have h3 := amountLimb_lt hf hj
    have h4 := amountLimb_lt hv hj
    have h5 := hcb j (by omega)
    have h6 := hcb (j + 1) (by omega)
    unfold modulus at e
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  have e0 := exact 0 (by decide)
  have e1 := exact 1 (by decide)
  have e2 := exact 2 (by decide)
  have e3 := exact 3 (by decide)
  have e4 := exact 4 (by decide)
  have e5 := exact 5 (by decide)
  simp only [Nat.reduceAdd] at e0 e1 e2 e3 e4 e5
  refine ⟨amount96_lt hv, amount96_lt ho, amount96_lt hr, amount96_lt hf, ?_⟩
  rw [amount96_limbs hv, amount96_limbs ho, amount96_limbs hr, amount96_limbs hf]
  omega

-- Sum of `n` bytes and BabyBear invertibility non-zero check.
def sumN (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN w n + w n

theorem sumN_le {w : Nat → Nat} {n : Nat} (hb : ∀ i < n, w i < 256) :
    sumN w n ≤ 255 * n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    simp only [sumN]
    have h1 := ih (fun i hi => hb i (by omega))
    have h2 := hb n (by omega)
    omega

theorem sumN_eq_zero_iff {w : Nat → Nat} {n : Nat} :
    sumN w n = 0 ↔ ∀ i < n, w i = 0 := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    constructor
    · intro hz i hi
      simp only [sumN] at hz
      by_cases hlt : i < n
      · exact ih.mp (by omega) i hlt
      · have : i = n := by omega
        subst this; omega
    · intro hall
      simp only [sumN]
      rw [ih.mpr (fun i hi => hall i (by omega)), hall n (by omega)]

theorem sum_mod_eq_zero_iff {w : Nat → Nat} {n : Nat}
    (hn : 255 * n < modulus) (hb : ∀ i < n, w i < 256) :
    sumN w n % modulus = 0 ↔ ∀ i < n, w i = 0 := by
  have hlt : sumN w n < modulus := Nat.lt_of_le_of_lt (sumN_le hb) hn
  rw [Nat.mod_eq_of_lt hlt]
  exact sumN_eq_zero_iff

theorem sum_inv_nonzero {w : Nat → Nat} {n inv : Nat}
    (_hn : 255 * n < modulus) (_hb : ∀ i < n, w i < 256)
    (hinv : (sumN w n * inv) % modulus = 1) :
    ∃ i < n, w i ≠ 0 := by
  apply Classical.byContradiction
  intro hall
  have hzero : ∀ i < n, w i = 0 := by
    intro i hi
    apply Classical.byContradiction
    intro hne
    exact hall ⟨i, hi, hne⟩
  have hs := sumN_eq_zero_iff.mpr hzero
  rw [hs, Nat.zero_mul, Nat.zero_mod] at hinv
  omega

-- 32-byte big-endian subtraction borrow chain soundness (used in DataHold).
private def readBETail (w : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | off, k + 1 => w off * 256 ^ k + readBETail w (off + 1) k

private theorem readBETail_lt {w : Nat → Nat} {off k : Nat}
    (hb : ∀ i, off ≤ i → i < off + k → w i < 256) :
    readBETail w off k < 256 ^ k := by
  induction k generalizing off with
  | zero => simp [readBETail]
  | succ k ih =>
    simp only [readBETail, Nat.pow_succ]
    have h0 := hb off (by omega) (by omega)
    have hrest := ih (off := off + 1) (fun i h1 h2 => hb i (by omega) (by omega))
    have hmul : w off * 256 ^ k ≤ 255 * 256 ^ k := Nat.mul_le_mul_right _ (by omega)
    omega

private theorem readBE_eq_readBETail (w : Nat → Nat) (n : Nat) :
    readBE w n = readBETail w 0 n := by
  suffices h : ∀ off k, readBE (fun i => w (off + i)) k = readBETail w off k by
    simpa using h 0 n
  intro off k
  induction k generalizing off with
  | zero => rfl
  | succ k ih =>
    have htail : ∀ m o, readBETail w o (m + 1) = readBETail w o m * 256 + w (o + m) := by
      intro m
      induction m with
      | zero => intro o; simp [readBETail]
      | succ m ihm =>
        intro o
        have hstep : readBETail w o (m + 2) = w o * 256 ^ (m + 1) + readBETail w (o + 1) (m + 1) := rfl
        have hprev : readBETail w o (m + 1) = w o * 256 ^ m + readBETail w (o + 1) m := rfl
        rw [hstep, ihm (o + 1), hprev, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ]
        have : o + 1 + m = o + (m + 1) := by omega
        rw [this, Nat.add_assoc]
    rw [readBE, ih off, htail k off]

theorem subBorrow_equation {a b d borrow : Nat → Nat}
    (ha : ∀ i < 32, a i < 256) (hb : ∀ i < 32, b i < 256) (hd : ∀ i < 32, d i < 256)
    (hbor : ∀ i < 32, borrow i ≤ 1) (hb32 : borrow 32 = 0)
    (hstep : ∀ i < 32,
      (a i + 256 * borrow i) % modulus = (b i + borrow (i + 1) + d i) % modulus) :
    readBE a 32 + 256 ^ 32 * borrow 0 = readBE b 32 + readBE d 32 := by
  have exact : ∀ i < 32, a i + 256 * borrow i = b i + borrow (i + 1) + d i := by
    intro i hi
    have e := hstep i hi
    have h1 := ha i hi
    have h2 := hb i hi
    have h3 := hd i hi
    have h4 := hbor i hi
    have h5 : borrow (i + 1) ≤ 1 := by
      by_cases hlt : i + 1 < 32
      · exact hbor (i + 1) hlt
      · have : i + 1 = 32 := by omega
        rw [this, hb32]; omega
    unfold modulus at e
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  have htail : ∀ k ≤ 32,
      readBETail a (32 - k) k + 256 ^ k * borrow (32 - k) =
      readBETail b (32 - k) k + readBETail d (32 - k) k := by
    intro k hk
    induction k with
    | zero => simp [readBETail, hb32]
    | succ k ih =>
      have hk' : k ≤ 32 := by omega
      have hidx : 32 - (k + 1) < 32 := by omega
      have hnext : 32 - (k + 1) + 1 = 32 - k := by omega
      have he := exact (32 - (k + 1)) hidx
      rw [hnext] at he
      have hih := ih hk'
      simp only [readBETail]
      rw [hnext, Nat.pow_succ']
      have hmul := congrArg (· * 256 ^ k) he
      simp only [Nat.add_mul] at hmul
      have hleft : 256 * borrow (32 - (k + 1)) * 256 ^ k = 256 * 256 ^ k * borrow (32 - (k + 1)) := by
        rw [Nat.mul_assoc, Nat.mul_comm (borrow (32 - (k + 1))) (256 ^ k), ← Nat.mul_assoc]
      have hright : borrow (32 - k) * 256 ^ k = 256 ^ k * borrow (32 - k) := Nat.mul_comm _ _
      rw [hleft, hright] at hmul
      omega
  have h32 := htail 32 (by decide)
  simpa [readBE_eq_readBETail] using h32

theorem subBorrow_lt_sound {a b d borrow : Nat → Nat}
    (ha : ∀ i < 32, a i < 256) (hb : ∀ i < 32, b i < 256) (hd : ∀ i < 32, d i < 256)
    (hbor : ∀ i < 32, borrow i ≤ 1) (hb32 : borrow 32 = 0)
    (hstep : ∀ i < 32,
      (a i + 256 * borrow i) % modulus = (b i + borrow (i + 1) + d i) % modulus)
    (hborrow0 : borrow 0 = 1) :
    readBE a 32 < readBE b 32 := by
  have heq := subBorrow_equation ha hb hd hbor hb32 hstep
  rw [hborrow0, Nat.mul_one] at heq
  have hd_lt : readBE d 32 < 256 ^ 32 := readBE_lt hd
  omega

-- Honest byte-by-byte big-endian subtraction witness generator (for completeness).
def subBorrowAt (a b : Nat → Nat) : Nat → Nat
  | 0 => if a 31 < b 31 then 1 else 0
  | k + 1 =>
    let idx := 31 - (k + 1)
    let bin := subBorrowAt a b k
    if a idx < b idx + bin then 1 else 0

def subBorrowVec (a b : Nat → Nat) (i : Nat) : Nat :=
  if i < 32 then subBorrowAt a b (31 - i) else 0

def subDiffVec (a b : Nat → Nat) (i : Nat) : Nat :=
  if i < 32 then a i + 256 * subBorrowVec a b i - (b i + subBorrowVec a b (i + 1)) else 0

theorem subBorrowVec_le_one (a b : Nat → Nat) (i : Nat) : subBorrowVec a b i ≤ 1 := by
  unfold subBorrowVec
  split
  · cases (31 - i) with
    | zero => simp [subBorrowAt]; split <;> omega
    | succ k => simp [subBorrowAt]; split <;> omega
  · omega

theorem subBorrowVec_32 (a b : Nat → Nat) : subBorrowVec a b 32 = 0 := by
  simp [subBorrowVec]

theorem subWitness_valid {a b : Nat → Nat}
    (ha : ∀ i < 32, a i < 256) (hb : ∀ i < 32, b i < 256) :
    (∀ i < 32, subDiffVec a b i < 256) ∧
    (∀ i < 32, (a i + 256 * subBorrowVec a b i) % modulus =
      (b i + subBorrowVec a b (i + 1) + subDiffVec a b i) % modulus) := by
  have hstep : ∀ i < 32,
      subBorrowVec a b i = if a i < b i + subBorrowVec a b (i + 1) then 1 else 0 := by
    intro i hi
    unfold subBorrowVec
    by_cases h31 : i = 31
    · subst h31
      simp [subBorrowAt]
    · have hlt : i + 1 < 32 := by omega
      have hk : 31 - i = (31 - (i + 1)) + 1 := by omega
      have hidx : 31 - ((31 - (i + 1)) + 1) = i := by omega
      simp only [hi, hlt, ↓reduceIte, hk, subBorrowAt, hidx]
  constructor
  · intro i hi
    have h1 := ha i hi
    have h2 := hb i hi
    have h3 := subBorrowVec_le_one a b (i + 1)
    have hs := hstep i hi
    unfold subDiffVec
    simp only [hi, ↓reduceIte]
    rw [hs]
    split <;> omega
  · intro i hi
    have h1 := ha i hi
    have h2 := hb i hi
    have h3 := subBorrowVec_le_one a b (i + 1)
    have hs := hstep i hi
    unfold subDiffVec
    simp only [hi, ↓reduceIte]
    congr 1
    rw [hs]
    split <;> omega

theorem subBorrowVec_zero_iff_lt {a b : Nat → Nat}
    (ha : ∀ i < 32, a i < 256) (hb : ∀ i < 32, b i < 256) :
    subBorrowVec a b 0 = 1 ↔ readBE a 32 < readBE b 32 := by
  obtain ⟨hd, hstep⟩ := subWitness_valid ha hb
  have heq := subBorrow_equation ha hb hd (fun i _ => subBorrowVec_le_one a b i)
    (subBorrowVec_32 a b) hstep
  have ha_lt := readBE_lt ha
  have hb_lt := readBE_lt hb
  have hd_lt := readBE_lt hd
  have h01 := subBorrowVec_le_one a b 0
  constructor
  · intro h1
    rw [h1, Nat.mul_one] at heq
    omega
  · intro hlt
    rcases (show subBorrowVec a b 0 = 0 ∨ subBorrowVec a b 0 = 1 by omega) with h0 | h1
    · rw [h0, Nat.mul_zero, Nat.add_zero] at heq
      omega
    · exact h1

end Ghost.Circuits

#print axioms Ghost.Circuits.zeroProduct
#print axioms Ghost.Circuits.asBit
#print axioms Ghost.Circuits.thetaParity_sound
#print axioms Ghost.Circuits.thetaParity_complete
#print axioms Ghost.Circuits.packBits_mod_inj
#print axioms Ghost.Circuits.conservation_nat_sound
#print axioms Ghost.Circuits.sum_inv_nonzero
#print axioms Ghost.Circuits.subBorrow_lt_sound
#print axioms Ghost.Circuits.subBorrowVec_zero_iff_lt
