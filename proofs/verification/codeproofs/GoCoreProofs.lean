import ExtractedGo
import ExtractedRust
import RustBuilderProofs

/-!
# Code-Level Proofs for Mechanically Translated Go Core Functions

Every theorem in this file proves properties directly of the Go functions
mechanically emitted into `ExtractedGo.lean` by `extract_go.go` from
`ghost-node`:

1. `consensus/ghostrules/reward.go` (`go_BlockReward`):
   genesis zero, height-1 initial reward, universal tail floor, upper bound,
   exact tail entry after 6 half-lives, and full monotonicity for all heights.
2. `consensus/ghostrules/timestamp.go` (`go_CheckTimestamp`):
   exact admissibility characterization, strict parent monotonicity, future
   drift ceiling, signed-64 overflow refusal, and cross-language equivalence
   with AST-extracted Rust `header_extension_and_time_guard`.
3. `core/ghostpriv/ghostpriv.go` and `reveal.go` (`go_CoverGas`,
   `go_WindowFeeGas`, `go_WindowStart`, `go_DecodeRevealDispatch`,
   `go_readAmount_ok`):
   exact fee split conservation (`burn + tip = total`), refusal when
   `fee < burn`, window-fee ceiling tenth and self-coverage, window alignment,
   exact v1/v2 reveal dispatch, and cross-language equivalence with AST-extracted
   Rust `amount_is_valid`.
4. `core/ghostpriv/escrow.go` (`go_EscrowSlot_Balanced`, `go_OpenEscrowSlot`,
   `go_PayEscrowSlot`, `go_RecommitEscrowSlot`, `go_DebitEscrowSlot`,
   `go_CloseEscrowSlot`):
   accounting conservation, non-underflow, nonce exhaustion guard, auto-close
   at zero remaining, closed-slot immutability, and multi-step trace invariance.
-/

namespace Ghost.CodeProofs.Go

/-! ## 1. Exact Unsigned 256-Bit Helper Lemmas -/

theorem u256Add_eq {a b : Nat} (h : a + b < U256_MOD) :
    u256Add a b = a + b := by
  unfold u256Add
  exact Nat.mod_eq_of_lt h

theorem u256Sub_eq {a b : Nat} (hle : b ≤ a) (hlt : a < U256_MOD) :
    u256Sub a b = a - b := by
  unfold u256Sub
  have ha : a % U256_MOD = a := Nat.mod_eq_of_lt hlt
  have hb : b % U256_MOD = b := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hlt)
  rw [ha, hb]
  have h1 : a + U256_MOD - b = (a - b) + U256_MOD := by omega
  rw [h1, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem u256Mul_eq {a b : Nat} (h : a * b < U256_MOD) :
    u256Mul a b = a * b := by
  unfold u256Mul
  exact Nat.mod_eq_of_lt h

theorem u256Div_eq {a b : Nat} (hb : 0 < b) :
    u256Div a b = a / b := by
  unfold u256Div
  have hne : (b == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  simp [hne]

theorem u256Mod_eq {a b : Nat} (hb : 0 < b) :
    u256Mod a b = a % b := by
  unfold u256Mod
  have hne : (b == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  simp [hne]

theorem u256Rsh_eq {a s : Nat} (hs : s < 256) :
    u256Rsh a s = a / 2^s := by
  unfold u256Rsh
  have hlt : ¬(s ≥ 256) := by omega
  simp [hlt]

theorem u256Rsh_ge {a s : Nat} (ha : a < U256_MOD) (hs : 256 ≤ s) :
    u256Rsh a s = a / 2^s := by
  unfold u256Rsh
  simp only [hs, ↓reduceIte]
  have hpow : U256_MOD ≤ 2^s := Nat.pow_le_pow_right (by decide) hs
  exact (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha hpow)).symm

theorem u256Rsh_exact {a s : Nat} (ha : a < U256_MOD) :
    u256Rsh a s = a / 2^s := by
  by_cases hs : s < 256
  · exact u256Rsh_eq hs
  · exact u256Rsh_ge ha (by omega)

/-! ## 2. Block Reward Proofs (`consensus/ghostrules/reward.go`) -/

def ONE_FIXED : Nat := 2^128

inductive LaunchProfile where
  | launch30s
  | launch60s
  deriving Repr, DecidableEq

def LaunchProfile.params : LaunchProfile → GoParams
  | .launch30s => Launch30s
  | .launch60s => Launch60s

def LaunchProfile.period (pr : LaunchProfile) : Nat :=
  EmissionHalfLife / pr.params.blockTime

private theorem reward_constants :
    0 < ONE_FIXED ∧
    ln2Fixed < ONE_FIXED ∧
    4 * ln2Fixed ≤ 3 * ONE_FIXED ∧
    ONE_FIXED * ONE_FIXED = U256_MOD ∧
    u256Lsh 1 fixedBits = ONE_FIXED := by
  decide

private theorem profile_facts (pr : LaunchProfile) :
    0 < pr.period ∧
    pr.period ≤ 2102400 ∧
    2102400 ≤ ONE_FIXED ∧
    4 * pr.period ≤ ln2Fixed ∧
    pr.params.tailReward ≤ pr.params.firstReward ∧
    pr.params.firstReward < ONE_FIXED ∧
    pr.params.firstReward / 2^6 ≤ pr.params.tailReward := by
  cases pr <;> decide

/-- Non-tail-recursive Horner expansion matching `go_BlockReward_loop`. -/
def hornerRec (u k : Nat) : Nat → Nat
  | 0 => ONE_FIXED
  | n + 1 => ONE_FIXED - (u * hornerRec u (k + 1) n / ONE_FIXED) / k

private theorem hornerRec_le_one (u k n : Nat) : hornerRec u k n ≤ ONE_FIXED := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => exact Nat.sub_le _ _

private theorem one_mul_lt_u256 {a b : Nat} (ha : a < ONE_FIXED) (hb : b ≤ ONE_FIXED) :
    a * b < U256_MOD := by
  rw [← reward_constants.2.2.2.1]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hb)
    (Nat.mul_lt_mul_of_pos_right ha reward_constants.1)

private theorem frac_bound {v : Nat} (hv : v ≤ ONE_FIXED) (x : Nat) :
    x * v / ONE_FIXED ≤ x := by
  have h1 := Nat.div_le_div_right (c := ONE_FIXED) (Nat.mul_le_mul_left x hv)
  rwa [Nat.mul_div_cancel x reward_constants.1] at h1

private theorem hornerRec_zero (k n : Nat) : hornerRec 0 k n = ONE_FIXED := by
  cases n <;> simp [hornerRec]

/-- Exact bridge from the AST-extracted uint256 tail-recursive Go loop
    `go_BlockReward_loop` to `hornerRec`, proving zero uint256 overflow or underflow. -/
theorem go_BlockReward_loop_eq_hornerRec {u : Nat} (hu : u < ONE_FIXED) :
    ∀ (k m : Nat),
      go_BlockReward_loop u ONE_FIXED k (hornerRec u (k + 1) m) = hornerRec u 1 (k + m) := by
  intro k
  induction k with
  | zero =>
    intro m
    simp only [Nat.zero_add]
    rfl
  | succ k ih =>
    intro m
    have hmul_lt : u * hornerRec u (k + 2) m < U256_MOD :=
      one_mul_lt_u256 hu (hornerRec_le_one u (k + 2) m)
    have ht_lt : (u * hornerRec u (k + 2) m / ONE_FIXED) / (k + 1) < ONE_FIXED := by
      have h1 : (u * hornerRec u (k + 2) m / ONE_FIXED) / (k + 1) ≤
          u * hornerRec u (k + 2) m / ONE_FIXED := Nat.div_le_self _ _
      have h2 := frac_bound (hornerRec_le_one u (k + 2) m) u
      omega
    have hone_lt : ONE_FIXED < U256_MOD := by decide
    have hfb : (2 : Nat) ^ fixedBits = ONE_FIXED := rfl
    have hstep :
        go_BlockReward_loop u ONE_FIXED (k + 1) (hornerRec u (k + 2) m) =
        go_BlockReward_loop u ONE_FIXED k (hornerRec u (k + 1) (m + 1)) := by
      change go_BlockReward_loop u ONE_FIXED k
          (u256Sub ONE_FIXED (u256Div (u256Rsh (u256Mul u (hornerRec u (k + 2) m)) fixedBits) (k + 1))) =
        go_BlockReward_loop u ONE_FIXED k (hornerRec u (k + 1) (m + 1))
      rw [u256Mul_eq hmul_lt, u256Rsh_eq (by decide : fixedBits < 256), hfb,
          u256Div_eq (by omega : 0 < k + 1), u256Sub_eq (Nat.le_of_lt ht_lt) hone_lt]
      rfl
    rw [hstep, ih (m + 1)]
    congr 1
    omega

/-- Exact arithmetic formula for AST-extracted `go_BlockReward` at any positive height. -/
theorem go_BlockReward_formula (pr : LaunchProfile) {h : Nat} (hh : 0 < h) :
    let e := h - 1
    let q := Nat.min (e / pr.period) maxHalvings
    let r := e % pr.period
    let u := r * ln2Fixed / pr.period
    let dec := (pr.params.firstReward * hornerRec u 1 hornerTerms) / 2^(128 + q)
    go_BlockReward pr.params h = Nat.max dec pr.params.tailReward := by
  intro e q r u dec
  have hpf := profile_facts pr
  have hper_pos : 0 < pr.period := hpf.1
  have hr_lt : r < pr.period := Nat.mod_lt e hper_pos
  have hr_mul : r * ln2Fixed < U256_MOD := by
    have hr_small : r < ONE_FIXED := by omega
    exact one_mul_lt_u256 hr_small (Nat.le_of_lt reward_constants.2.1)
  have hu_lt_ln2 : u < ln2Fixed := by
    have : r * ln2Fixed < pr.period * ln2Fixed :=
      Nat.mul_lt_mul_of_pos_right hr_lt (by decide)
    exact (Nat.div_lt_iff_lt_mul hper_pos).mpr (by rw [Nat.mul_comm pr.period ln2Fixed] at this; exact this)
  have hu_lt_one : u < ONE_FIXED := Nat.lt_trans hu_lt_ln2 reward_constants.2.1
  have hdec_mul : pr.params.firstReward * hornerRec u 1 hornerTerms < U256_MOD :=
    one_mul_lt_u256 hpf.2.2.2.2.2.1 (hornerRec_le_one u 1 hornerTerms)
  have hne : (h == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  unfold go_BlockReward
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hper_eq : EmissionHalfLife / pr.params.blockTime = pr.period := rfl
  simp only [hper_eq]
  rw [u256Mul_eq hr_mul, u256Div_eq hper_pos, reward_constants.2.2.2.2]
  have hloop : go_BlockReward_loop u ONE_FIXED hornerTerms ONE_FIXED =
      hornerRec u 1 hornerTerms := by
    simpa [hornerRec] using go_BlockReward_loop_eq_hornerRec hu_lt_one hornerTerms 0
  rw [hloop, u256Mul_eq hdec_mul, u256Rsh_exact hdec_mul]
  change (if dec > pr.params.tailReward then dec else pr.params.tailReward) =
    Nat.max dec pr.params.tailReward
  simp only [Nat.max_def]
  split <;> split <;> omega

private theorem horner_innerLower {x k : Nat} (hx : x < ln2Fixed) (hk : 2 ≤ k) (n : Nat) :
    5 * ONE_FIXED ≤ 8 * hornerRec x k n := by
  cases n with
  | zero => rw [hornerRec]; omega
  | succ n =>
    have hsmall := reward_constants.2.2.1
    have hd : (x * hornerRec x (k + 1) n / ONE_FIXED) / k ≤ x / 2 :=
      Nat.le_trans (Nat.div_le_div_left hk (by decide))
        (Nat.div_le_div_right (frac_bound (hornerRec_le_one ..) x))
    rw [hornerRec]
    omega

private theorem horner_productOrder {x y a b : Nat}
    (dist : x + 4 ≤ y) (small : y < ln2Fixed)
    (enough : 5 * ONE_FIXED ≤ 8 * b) (close : a ≤ b + (y - x) / 2 + 1) :
    x * a ≤ y * b := by
  have left : 4 * x ≤ 3 * ONE_FIXED := by have := reward_constants.2.2.1; omega
  have right : 4 * (a - b) ≤ 3 * (y - x) := by omega
  have lhs := Nat.mul_le_mul left right
  rw [Nat.mul_mul_mul_comm 4, Nat.mul_mul_mul_comm 3] at lhs
  have rhs := Nat.mul_le_mul_right (y - x) enough
  rw [Nat.mul_assoc, Nat.mul_assoc] at rhs
  have mul : x * (a - b) ≤ b * (y - x) := by omega
  rw [Nat.mul_sub, Nat.mul_comm b, Nat.sub_mul] at mul
  have lo := Nat.mul_le_mul_right b (by omega : x ≤ y)
  omega

private theorem horner_fixedChange {x y a b : Nat} (ab : b ≤ a) (bound : b ≤ ONE_FIXED) :
    y * b / ONE_FIXED ≤ x * a / ONE_FIXED + (y - x) := by
  have h := Nat.mul_le_mul_left (y - x) bound
  rw [Nat.sub_mul] at h
  have := Nat.mul_le_mul_left x ab
  have le : y * b ≤ x * a + (y - x) * ONE_FIXED := by omega
  have res := Nat.div_le_div_right (c := ONE_FIXED) le
  rwa [Nat.add_mul_div_right _ _ reward_constants.1] at res

private theorem horner_integerChange {u v d k : Nat} (hk : 2 ≤ k) (upper : v ≤ u + d) :
    v / k ≤ u / k + d / 2 + 1 := by
  have pos : 0 < k := by omega
  have tail := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (u / k))
  rw [Nat.succ_eq_add_one] at tail
  have room := Nat.mul_le_mul_left (d / 2 + 1) hk
  have bound : v < (u / k + 1 + (d / 2 + 1)) * k := by
    rw [Nat.add_mul]; omega
  have := (Nat.div_lt_iff_lt_mul pos).mpr bound
  omega

private theorem horner_innerChange {x y : Nat}
    (dist : x + 4 ≤ y) (small : y < ln2Fixed) (n k : Nat) (hk : 2 ≤ k) :
    hornerRec y k n ≤ hornerRec x k n ∧
    hornerRec x k n ≤ hornerRec y k n + (y - x) / 2 + 1 := by
  induction n generalizing k with
  | zero => simp [hornerRec]; omega
  | succ n ih =>
    have hnext : 2 ≤ k + 1 := by omega
    obtain ⟨order, close⟩ := ih (k + 1) hnext
    have products := horner_productOrder dist small (horner_innerLower small hnext n) close
    have base := horner_fixedChange (x := x) (y := y) order (hornerRec_le_one ..)
    have inc := horner_integerChange hk base
    have mono := Nat.div_le_div_right (c := k) (Nat.div_le_div_right (c := ONE_FIXED) products)
    simp only [hornerRec]
    omega

private theorem horner_outerChange {x y : Nat}
    (dist : x + 4 ≤ y) (small : y < ln2Fixed) (n : Nat) :
    hornerRec y 1 (n + 1) ≤ hornerRec x 1 (n + 1) := by
  have close := (horner_innerChange dist small n 2 (by decide)).2
  have products := horner_productOrder dist small (horner_innerLower small (Nat.le_refl 2) n) close
  rw [hornerRec, hornerRec]
  exact Nat.sub_le_sub_left (Nat.div_le_div_right (Nat.div_le_div_right products)) _

private theorem scaled_separated (pr : LaunchProfile) {a b : Nat} (hlt : a < b) :
    a * ln2Fixed / pr.period + 4 ≤ b * ln2Fixed / pr.period := by
  have hpf := profile_facts pr
  have hstep : a * ln2Fixed + 4 * pr.period ≤ b * ln2Fixed := by
    have hmul : (a + 1) * ln2Fixed ≤ b * ln2Fixed := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have := hpf.2.2.2.1
    omega
  have hdiv := Nat.div_le_div_right (c := pr.period) hstep
  rwa [Nat.add_mul_div_right _ _ hpf.1] at hdiv

private theorem within_period_mono (pr : LaunchProfile) {a b : Nat}
    (hle : a ≤ b) (hb : b < pr.period) :
    hornerRec (b * ln2Fixed / pr.period) 1 hornerTerms ≤
      hornerRec (a * ln2Fixed / pr.period) 1 hornerTerms := by
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact Nat.le_refl _
  · have hpf := profile_facts pr
    have hy_small : b * ln2Fixed / pr.period < ln2Fixed := by
      have : b * ln2Fixed < pr.period * ln2Fixed :=
        Nat.mul_lt_mul_of_pos_right hb (by decide)
      exact (Nat.div_lt_iff_lt_mul hpf.1).mpr (by rw [Nat.mul_comm pr.period ln2Fixed] at this; exact this)
    exact horner_outerChange (scaled_separated pr hlt) hy_small 23

private theorem last_fraction_ge_half (pr : LaunchProfile) :
    ONE_FIXED ≤ hornerRec ((pr.period - 1) * ln2Fixed / pr.period) 1 hornerTerms * 2 := by
  cases pr <;> decide

private theorem fraction_ge_half (pr : LaunchProfile) {r : Nat} (hr : r < pr.period) :
    ONE_FIXED ≤ hornerRec (r * ln2Fixed / pr.period) 1 hornerTerms * 2 := by
  have hpf := profile_facts pr
  have hend : pr.period - 1 < pr.period := by omega
  exact Nat.le_trans (last_fraction_ge_half pr)
    (Nat.mul_le_mul_right 2 (within_period_mono pr (by omega) hend))

private theorem dec_at_tail (pr : LaunchProfile) {q r : Nat} (hlate : 6 ≤ q) :
    pr.params.firstReward * hornerRec (r * ln2Fixed / pr.period) 1 hornerTerms /
      2^(128 + Nat.min q maxHalvings) ≤ pr.params.tailReward := by
  have hpf := profile_facts pr
  have h1 : pr.params.firstReward * hornerRec (r * ln2Fixed / pr.period) 1 hornerTerms /
      2^(128 + Nat.min q maxHalvings) =
      (pr.params.firstReward * hornerRec (r * ln2Fixed / pr.period) 1 hornerTerms / ONE_FIXED) /
      2^(Nat.min q maxHalvings) := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]; rfl
  rw [h1]
  have h2 : (pr.params.firstReward * hornerRec (r * ln2Fixed / pr.period) 1 hornerTerms / ONE_FIXED) /
      2^(Nat.min q maxHalvings) ≤ pr.params.firstReward / 2^(Nat.min q maxHalvings) :=
    Nat.div_le_div_right (frac_bound (hornerRec_le_one ..) _)
  have henough : 6 ≤ Nat.min q maxHalvings := by simp only [maxHalvings, Nat.min_def]; split <;> omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) henough
  exact Nat.le_trans h2 (Nat.le_trans (Nat.div_le_div_left hpow (by decide)) hpf.2.2.2.2.2.2)

private theorem dec_across_periods (pr : LaunchProfile) {q r s : Nat}
    (hr : r < pr.period) (hearly : q < 6) :
    pr.params.firstReward * hornerRec (s * ln2Fixed / pr.period) 1 hornerTerms /
      2^(128 + Nat.min (q + 1) maxHalvings) ≤
    pr.params.firstReward * hornerRec (r * ln2Fixed / pr.period) 1 hornerTerms /
      2^(128 + Nat.min q maxHalvings) := by
  have hq1 : Nat.min (q + 1) maxHalvings = q + 1 := by simp only [maxHalvings, Nat.min_def]; split <;> omega
  have hq0 : Nat.min q maxHalvings = q := by simp only [maxHalvings, Nat.min_def]; split <;> omega
  have hlhs : pr.params.firstReward * hornerRec (s * ln2Fixed / pr.period) 1 hornerTerms /
      2^(128 + Nat.min (q + 1) maxHalvings) ≤
      (pr.params.firstReward / 2) / 2^q := by
    rw [hq1, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    rw [Nat.pow_succ 2 q, Nat.mul_comm (2^q) 2, ← Nat.div_div_eq_div_mul]
    have hb : pr.params.firstReward * hornerRec (s * ln2Fixed / pr.period) 1 hornerTerms /
        2^128 ≤ pr.params.firstReward := frac_bound (hornerRec_le_one ..) _
    exact Nat.div_le_div_right (Nat.div_le_div_right hb)
  have hrhs : pr.params.firstReward * hornerRec (r * ln2Fixed / pr.period) 1 hornerTerms /
      2^(128 + Nat.min q maxHalvings) =
      (pr.params.firstReward * hornerRec (r * ln2Fixed / pr.period) 1 hornerTerms / ONE_FIXED) / 2^q := by
    rw [hq0, Nat.pow_add, ← Nat.div_div_eq_div_mul]; rfl
  rw [hrhs]
  refine Nat.le_trans hlhs (Nat.div_le_div_right ?_)
  have hhalf := Nat.mul_le_mul_left pr.params.firstReward (fraction_ge_half pr hr)
  rw [← Nat.mul_assoc] at hhalf
  have hi := Nat.mul_div_le pr.params.firstReward 2
  rw [Nat.mul_comm] at hi
  have hbd := Nat.mul_le_mul_right ONE_FIXED hi
  rw [Nat.mul_right_comm] at hbd
  exact (Nat.le_div_iff_mul_le reward_constants.1).mpr
    (Nat.le_of_mul_le_mul_right (Nat.le_trans hbd hhalf) (by decide))

/-- Genesis height pays zero reward for any parameters. -/
theorem go_BlockReward_zero (p : GoParams) : go_BlockReward p 0 = 0 := by
  simp [go_BlockReward]

/-- Every positive height pays at least `p.tailReward` for ANY parameters. -/
theorem go_BlockReward_tail_floor (p : GoParams) {h : Nat} (hh : 0 < h) :
    p.tailReward ≤ go_BlockReward p h := by
  have hne : (h == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  unfold go_BlockReward
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

/-- Height 1 pays the exact initial reward `p.firstReward`. -/
theorem go_BlockReward_one (pr : LaunchProfile) :
    go_BlockReward pr.params 1 = pr.params.firstReward := by
  rw [go_BlockReward_formula pr (by omega)]
  have hpf := profile_facts pr
  have h0div : 0 / pr.period = 0 := Nat.zero_div _
  have h0mod : 0 % pr.period = 0 := Nat.zero_mod _
  simp only [Nat.sub_self, h0div, h0mod, Nat.zero_mul,
    Nat.min_eq_left (Nat.zero_le _), Nat.add_zero, hornerRec_zero]
  change Nat.max (pr.params.firstReward * ONE_FIXED / ONE_FIXED) pr.params.tailReward =
    pr.params.firstReward
  rw [Nat.mul_div_cancel _ reward_constants.1]
  exact Nat.max_eq_left hpf.2.2.2.2.1

/-- From 6 half-lives onward, the AST-extracted Go reward equals the tail floor exactly. -/
theorem go_BlockReward_tail_after_six (pr : LaunchProfile) {h : Nat}
    (hlate : 1 + 6 * pr.period ≤ h) :
    go_BlockReward pr.params h = pr.params.tailReward := by
  rw [go_BlockReward_formula pr (by omega)]
  have hpf := profile_facts pr
  have hq : 6 ≤ (h - 1) / pr.period :=
    (Nat.le_div_iff_mul_le hpf.1).mpr (by omega)
  exact Nat.max_eq_right (dec_at_tail pr hq)

/-- Full monotonicity of AST-extracted `go_BlockReward` for all positive heights `1 ≤ h₁ ≤ h₂`. -/
theorem go_BlockReward_monotone (pr : LaunchProfile) {h₁ h₂ : Nat}
    (hpos : 1 ≤ h₁) (hle : h₁ ≤ h₂) :
    go_BlockReward pr.params h₂ ≤ go_BlockReward pr.params h₁ := by
  rw [go_BlockReward_formula pr (by omega), go_BlockReward_formula pr (by omega)]
  have hpf := profile_facts pr
  let e₁ := h₁ - 1
  let e₂ := h₂ - 1
  have he : e₁ ≤ e₂ := by omega
  have hq_le : e₁ / pr.period ≤ e₂ / pr.period := Nat.div_le_div_right he
  have hr₁ : e₁ % pr.period < pr.period := Nat.mod_lt e₁ hpf.1
  have hr₂ : e₂ % pr.period < pr.period := Nat.mod_lt e₂ hpf.1
  apply Nat.max_le.mpr
  refine ⟨?_, Nat.le_max_right ..⟩
  by_cases hlate : 6 ≤ e₂ / pr.period
  · exact Nat.le_trans (dec_at_tail pr hlate) (Nat.le_max_right ..)
  apply Nat.le_trans _ (Nat.le_max_left ..)
  rcases Nat.eq_or_lt_of_le hq_le with hsame | hmore
  · have hrem : e₁ % pr.period ≤ e₂ % pr.period := by
      rw [Nat.mod_eq_sub_mul_div, Nat.mod_eq_sub_mul_div, hsame]
      omega
    rw [hsame]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (within_period_mono pr hrem hr₂))
  · have hhigher :
        pr.params.firstReward * hornerRec ((e₂ % pr.period) * ln2Fixed / pr.period) 1 hornerTerms /
          2^(128 + Nat.min (e₂ / pr.period) maxHalvings) ≤
        pr.params.firstReward * hornerRec ((e₂ % pr.period) * ln2Fixed / pr.period) 1 hornerTerms /
          2^(128 + Nat.min (e₁ / pr.period + 1) maxHalvings) := by
      have hl : 128 + Nat.min (e₁ / pr.period + 1) maxHalvings ≤
          128 + Nat.min (e₂ / pr.period) maxHalvings := by
        simp only [maxHalvings, Nat.min_def]; split <;> split <;> omega
      exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hl) (Nat.pow_pos (by decide))
    exact Nat.le_trans hhigher (dec_across_periods pr hr₁ (by omega))

/-- Universal upper bound: for every height `h : Nat` (including genesis), the
    AST-extracted Go block reward never exceeds `firstReward`. -/
theorem go_BlockReward_upper_bound (pr : LaunchProfile) (h : Nat) :
    go_BlockReward pr.params h ≤ pr.params.firstReward := by
  cases h with
  | zero => rw [go_BlockReward_zero]; exact Nat.zero_le _
  | succ k =>
    have hmono := go_BlockReward_monotone pr (Nat.le_refl 1) (Nat.succ_le_succ (Nat.zero_le k))
    rwa [go_BlockReward_one pr] at hmono

/-! ## 3. Timestamp Guard Proofs (`consensus/ghostrules/timestamp.go`) -/

/-- Exact admissibility characterization of AST-extracted `go_CheckTimestamp`. -/
theorem go_CheckTimestamp_iff (p : GoParams) (parentTime blockTime now : Nat) :
    go_CheckTimestamp p parentTime blockTime now = .ok ↔
      (blockTime < maxTimestamp ∧ parentTime < blockTime ∧ blockTime ≤ now + p.futureDrift) := by
  unfold go_CheckTimestamp
  by_cases h1 : blockTime ≥ maxTimestamp
  · simp [h1]; omega
  · by_cases h2 : blockTime ≤ parentTime
    · simp [h1, h2]; omega
    · by_cases h3 : blockTime > p.futureDrift ∧ blockTime - p.futureDrift > now
      · have hb : ((blockTime > p.futureDrift) && ((blockTime - p.futureDrift) > now)) = true := by
          simp [h3.1, h3.2]
        simp [h1, h2, hb]; omega
      · have hb : ((blockTime > p.futureDrift) && ((blockTime - p.futureDrift) > now)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp [h1, h2, hb]; omega

/-- Strict timestamp monotonicity: any accepted block has `parentTime < blockTime`. -/
theorem go_CheckTimestamp_strict_monotone {p : GoParams} {parentTime blockTime now : Nat}
    (h : go_CheckTimestamp p parentTime blockTime now = .ok) :
    parentTime < blockTime :=
  ((go_CheckTimestamp_iff p parentTime blockTime now).mp h).2.1

/-- Future-drift ceiling: any accepted block has `blockTime ≤ now + p.futureDrift`. -/
theorem go_CheckTimestamp_future_ceiling {p : GoParams} {parentTime blockTime now : Nat}
    (h : go_CheckTimestamp p parentTime blockTime now = .ok) :
    blockTime ≤ now + p.futureDrift :=
  ((go_CheckTimestamp_iff p parentTime blockTime now).mp h).2.2

/-- Equal parent and child timestamps are always rejected. -/
theorem go_CheckTimestamp_rejects_equal_parent (p : GoParams) (t now : Nat) :
    go_CheckTimestamp p t t now ≠ .ok := by
  intro h
  have := go_CheckTimestamp_strict_monotone h
  omega

/-- Signed-64 overflow (`blockTime ≥ 2^63`) returns `errOverflow`. -/
theorem go_CheckTimestamp_rejects_overflow (p : GoParams) (parentTime blockTime now : Nat)
    (hov : maxTimestamp ≤ blockTime) :
    go_CheckTimestamp p parentTime blockTime now = .errOverflow := by
  unfold go_CheckTimestamp
  simp [hov]

/-- Cross-language Rust↔Go equivalence: on every valid next-height step without
    `u64` clock saturation, AST-extracted Go `go_CheckTimestamp` and AST-extracted
    Rust `header_extension_and_time_guard` accept the exact same timestamps. -/
theorem timestamp_guard_rust_go_equiv (p : GoParams)
    (parentNum parentTime blockTime now : Nat)
    (hnum : parentNum < Rust.U64_MAX)
    (hbt : blockTime ≤ Rust.U64_MAX) :
    go_CheckTimestamp p parentTime blockTime now = .ok ↔
      Rust.header_extension_and_time_guard p.futureDrift parentNum parentTime (parentNum + 1)
        blockTime now = .ok () := by
  rw [go_CheckTimestamp_iff, Rust.rust_header_guard_iff hbt]
  have hlim : maxTimestamp = Rust.TIMESTAMP_LIMIT := rfl
  rw [hlim]
  constructor
  · intro ⟨h1, h2, h3⟩
    exact ⟨rfl, by omega, h2, h1, h3⟩
  · intro ⟨_, _, h2, h1, h3⟩
    exact ⟨h1, h2, h3⟩

/-! ## 4. Private Reveal Fee Split, Dispatch, and Amount Guard (`ghostpriv.go`, `reveal.go`) -/

/-- Exact conservation and floor bounds for AST-extracted `go_CoverGas`. -/
theorem go_CoverGas_conservation {f out : GoFee} {beta : Int} {gas : Nat}
    (htot : f.total < U256_MOD)
    (hok : go_CoverGas f beta gas = .ok out) :
    0 ≤ beta ∧
    out.burn + out.tip = f.total ∧
    out.burn = gas * Nat.max f.price beta.toNat ∧
    gas * f.price ≤ out.burn ∧
    gas * beta.toNat ≤ out.burn ∧
    out.tip ≤ f.total := by
  unfold go_CoverGas at hok
  by_cases hneg : beta < 0
  · simp [hneg] at hok
  · simp only [hneg, ↓reduceIte] at hok
    by_cases hbig : beta.toNat ≥ U256_MOD
    · simp [hbig] at hok
    · simp only [hbig, ↓reduceIte] at hok
      let b := if beta.toNat < f.price then f.price else beta.toNat
      have hb_eq : b = Nat.max f.price beta.toNat := by
        dsimp [b]; simp only [Nat.max_def]; split <;> split <;> omega
      unfold u256MulOverflow at hok
      change (let b0 := b;
        let (burn, overflow) := if gas * b0 ≥ U256_MOD then ((gas * b0) % U256_MOD, true) else (gas * b0, false)
        if overflow || decide (burn > f.total) then Except.error FeeError.revealCover
        else Except.ok { f with burn := burn, tip := u256Sub f.total burn }) = Except.ok out at hok
      dsimp only at hok
      by_cases hmul : gas * b ≥ U256_MOD
      · simp [hmul] at hok
      · simp only [hmul, ↓reduceIte, Bool.false_or] at hok
        by_cases hgt : gas * b > f.total
        · simp [hgt] at hok
        · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
          subst hok
          have hburn_le : gas * b ≤ f.total := by omega
          have hsub : u256Sub f.total (gas * b) = f.total - gas * b :=
            u256Sub_eq hburn_le htot
          refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp; rw [hsub]; omega
          · dsimp; rw [hb_eq]
          · dsimp; rw [hb_eq]; exact Nat.mul_le_mul_left gas (Nat.le_max_left _ _)
          · dsimp; rw [hb_eq]; exact Nat.mul_le_mul_left gas (Nat.le_max_right _ _)
          · dsimp; rw [hsub]; omega

/-- `go_CoverGas` refuses whenever `f.total < gas * max(f.price, beta)`. -/
theorem go_CoverGas_refuses_short_fee {f : GoFee} {beta : Int} {gas : Nat}
    (hnonneg : 0 ≤ beta)
    (hshort : f.total < gas * Nat.max f.price beta.toNat) :
    go_CoverGas f beta gas = .error .revealCover := by
  unfold go_CoverGas
  have hnotneg : ¬(beta < 0) := by omega
  simp only [hnotneg, ↓reduceIte]
  by_cases hbig : beta.toNat ≥ U256_MOD
  · simp [hbig]
  · simp only [hbig, ↓reduceIte]
    let b := if beta.toNat < f.price then f.price else beta.toNat
    have hb_eq : b = Nat.max f.price beta.toNat := by
      dsimp [b]; simp only [Nat.max_def]; split <;> split <;> omega
    rw [← hb_eq] at hshort
    change (let (burn, overflow) := u256MulOverflow gas b
      if overflow || decide (burn > f.total) then Except.error FeeError.revealCover
      else Except.ok { f with burn := burn, tip := u256Sub f.total burn }) = Except.error FeeError.revealCover
    unfold u256MulOverflow
    by_cases hmul : gas * b ≥ U256_MOD
    · simp [hmul]
    · simp only [hmul, ↓reduceIte, Bool.false_or]
      have hgt : (gas * b > f.total) = true := by simp [hshort]
      simp [hgt]

/-- `go_CoverGas` refuses any negative base fee with `FeeError.baseFee`. -/
theorem go_CoverGas_refuses_negative_beta (f : GoFee) {beta : Int} (gas : Nat)
    (hneg : beta < 0) :
    go_CoverGas f beta gas = .error .baseFee := by
  unfold go_CoverGas
  simp [hneg]

/-- Exact fee-split conservation and ceiling-tenth tip law for AST-extracted `go_WindowFeeGas`. -/
theorem go_WindowFeeGas_conservation {bRef : Int} {gas : Nat} {f : GoFee}
    (hok : go_WindowFeeGas bRef gas = .ok f) :
    f.burn + f.tip = f.total ∧
    f.burn = f.basePart ∧
    f.basePart = gas * f.price ∧
    f.basePart ≤ 10 * f.tip ∧
    10 * f.tip < f.basePart + 10 ∧
    f.total < U256_MOD := by
  unfold go_WindowFeeGas at hok
  by_cases hneg : bRef < 0
  · simp [hneg] at hok
  · simp only [hneg, ↓reduceIte] at hok
    by_cases hbig : bRef.toNat ≥ U256_MOD
    · simp [hbig] at hok
    · simp only [hbig, ↓reduceIte] at hok
      cases hsteps : go_WindowFeeSteps FeeSteps bRef.toNat with
      | none => simp [hsteps] at hok
      | some u =>
        simp only [hsteps] at hok
        unfold u256MulOverflow at hok
        by_cases hmul : gas * u ≥ U256_MOD
        · simp [hmul] at hok
        · simp only [hmul, ↓reduceIte] at hok
          let base := gas * u
          have hbase_lt : base < U256_MOD := by omega
          have hdiv10 : u256Div base 10 = base / 10 := u256Div_eq (by decide)
          have hmod10 : u256Mod base 10 = base % 10 := u256Mod_eq (by decide)
          have htip_lt : base / 10 + 1 < U256_MOD := by
            have : base / 10 ≤ base := Nat.div_le_self _ _
            have hmod_big : 10 < U256_MOD := by decide
            omega
          have htip_add : u256Add (base / 10) 1 = base / 10 + 1 := u256Add_eq htip_lt
          change (let tip := u256Div base 10
            let tip := if !(u256Mod base 10 == 0) then u256Add tip 1 else tip
            let (total, overflow) := u256AddOverflow base tip
            if overflow then Except.error FeeError.baseFee
            else Except.ok { price := u, basePart := base, burn := base, tip := tip, total := total }) = Except.ok f at hok
          dsimp only at hok
          rw [hdiv10, hmod10, htip_add] at hok
          let tip := if !(base % 10 == 0) then base / 10 + 1 else base / 10
          change (let (total, overflow) := u256AddOverflow base tip
            if overflow then Except.error FeeError.baseFee
            else Except.ok { price := u, basePart := base, burn := base, tip := tip, total := total }) = Except.ok f at hok
          unfold u256AddOverflow at hok
          by_cases htot_ov : base + tip ≥ U256_MOD
          · simp [htot_ov] at hok
          · simp only [htot_ov, ↓reduceIte, Bool.false_eq_true, Except.ok.injEq] at hok
            subst hok
            have htip_bounds : base ≤ 10 * tip ∧ 10 * tip < base + 10 := by
              dsimp [tip]
              by_cases hrem : base % 10 = 0
              · have hbe : (base % 10 == 0) = true := by simp [hrem]
                simp [hbe]; omega
              · have hne : (base % 10 == 0) = false := by
                  simp only [beq_eq_false_iff_ne]; exact hrem
                simp [hne]; omega
            refine ⟨rfl, rfl, rfl, htip_bounds.1, htip_bounds.2, ?_⟩
            dsimp only; omega

/-- Nominal window fees cover any block base fee `0 ≤ beta ≤ f.price` with exact nominal split. -/
theorem go_WindowFeeGas_self_cover {bRef beta : Int} {gas : Nat} {f : GoFee}
    (hwin : go_WindowFeeGas bRef gas = .ok f)
    (hnonneg : 0 ≤ beta)
    (hle : beta.toNat ≤ f.price) :
    go_CoverGas f beta gas = .ok f := by
  have hc := go_WindowFeeGas_conservation hwin
  have hprice_lt : f.price < U256_MOD := by
    unfold go_WindowFeeGas at hwin
    by_cases hneg : bRef < 0
    · simp [hneg] at hwin
    · simp only [hneg, ↓reduceIte] at hwin
      by_cases hbig : bRef.toNat ≥ U256_MOD
      · simp [hbig] at hwin
      · simp only [hbig, ↓reduceIte] at hwin
        cases hsteps : go_WindowFeeSteps FeeSteps bRef.toNat with
        | none => simp [hsteps] at hwin
        | some u =>
          simp only [hsteps] at hwin
          have hu_lt : u < U256_MOD := by
            unfold FeeSteps go_WindowFeeSteps go_WindowFeeStep u256AddOverflow at hsteps
            simp only [Option.bind_eq_bind] at hsteps
            by_cases h1 : bRef.toNat + u256Div bRef.toNat 8 ≥ U256_MOD
            · simp [h1] at hsteps
            · simp only [h1, ↓reduceIte] at hsteps
              by_cases h2 : bRef.toNat + u256Div bRef.toNat 8 + u256Div bRef.toNat 20000 ≥ U256_MOD
              · simp [h2] at hsteps
              · simp only [h2, ↓reduceIte] at hsteps
                by_cases h3 : bRef.toNat + u256Div bRef.toNat 8 + u256Div bRef.toNat 20000 + 1 ≥ U256_MOD
                · simp [h3] at hsteps
                · simp only [h3, ↓reduceIte, Bool.or_self, Bool.false_eq_true, Option.bind_some,
                    go_WindowFeeSteps, Option.some.injEq] at hsteps
                  subst hsteps; omega
          unfold u256MulOverflow at hwin
          by_cases hmul : gas * u ≥ U256_MOD
          · simp [hmul] at hwin
          · simp only [hmul, ↓reduceIte, Bool.false_eq_true] at hwin
            let tip0 := if !(u256Mod (gas * u) 10 == 0) then u256Add (u256Div (gas * u) 10) 1
              else u256Div (gas * u) 10
            change (let (total, overflow) := u256AddOverflow (gas * u) tip0
              if overflow then Except.error FeeError.baseFee
              else Except.ok { price := u, basePart := gas * u, burn := gas * u, tip := tip0, total := total }) = Except.ok f at hwin
            unfold u256AddOverflow at hwin
            by_cases htot : gas * u + tip0 ≥ U256_MOD
            · simp [htot] at hwin
            · simp only [htot, ↓reduceIte, Bool.false_eq_true, Except.ok.injEq] at hwin
              subst hwin; exact hu_lt
  unfold go_CoverGas
  have hnotneg : ¬(beta < 0) := by omega
  have hnotbig : ¬(beta.toNat ≥ U256_MOD) := by omega
  simp only [hnotneg, hnotbig, ↓reduceIte]
  have hb : (if beta.toNat < f.price then f.price else beta.toNat) = f.price := by
    split <;> omega
  rw [hb]
  have hmul_eq : gas * f.price = f.burn := by omega
  have hmul_lt : ¬(gas * f.price ≥ U256_MOD) := by omega
  have hgt_false : ¬(gas * f.price > f.total) := by omega
  unfold u256MulOverflow
  simp only [hmul_lt, ↓reduceIte, Bool.false_or, hgt_false, decide_false, Bool.false_eq_true]
  have hsub : u256Sub f.total f.burn = f.tip := by
    rw [u256Sub_eq (by omega) hc.2.2.2.2.2]; omega
  rw [hmul_eq, hsub]

/-- Fee-window alignment: `go_WindowStart h` is the largest multiple of 4 at most `h`. -/
theorem go_WindowStart_bounds (h : Nat) :
    go_WindowStart h ≤ h ∧ go_WindowStart h % 4 = 0 ∧ h < go_WindowStart h + 4 := by
  unfold go_WindowStart
  omega

/-- Exact characterization of AST-extracted `go_DecodeRevealDispatch` across v2 and v1. -/
theorem go_DecodeRevealDispatch_iff (txType envLen version : Nat) (tagZero : Bool)
    (outVer outGas : Nat) :
    go_DecodeRevealDispatch txType envLen version tagZero = .ok (outVer, outGas) ↔
      txType = GhostRevealTxType ∧
      ((envLen = EnvelopeSize ∧ version = RevealVersion ∧ tagZero = false ∧
          outVer = RevealVersion ∧ outGas = GasPriv) ∨
       (envLen = EnvelopeSizeV1 ∧ version = RevealVersionV1 ∧
          outVer = RevealVersionV1 ∧ outGas = GasPrivV1)) := by
  unfold go_DecodeRevealDispatch go_Reveal_Gas go_Reveal_IsV1
  have hsz_ne : EnvelopeSize ≠ EnvelopeSizeV1 := by decide
  have hsz_pos : EnvelopeSize ≠ 0 := by decide
  have hsz1_pos : EnvelopeSizeV1 ≠ 0 := by decide
  have hv_ne : RevealVersion ≠ RevealVersionV1 := by decide
  by_cases htx : txType = GhostRevealTxType
  · subst htx
    by_cases he2 : envLen = EnvelopeSize
    · subst he2
      have hne0 : (EnvelopeSize == 0) = false := by simp [hsz_pos]
      simp only [hne0, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true]
      by_cases hv : version = RevealVersion
      · subst hv
        have hnotv1 : (RevealVersion == RevealVersionV1) = false := by
          simp only [beq_eq_false_iff_ne]; exact hv_ne
        cases tagZero with
        | true =>
          simp [hnotv1, hsz_ne]
        | false =>
          simp only [bne_self_eq_false, hnotv1, Bool.not_false, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, Except.ok.injEq, Prod.mk.injEq, hsz_ne, false_and, or_false, true_and]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
          · intro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
      · have hne : (version != RevealVersion) = true := by
          simp only [bne_iff_ne]; exact hv
        simp [hne, hv, hsz_ne]
    · by_cases he1 : envLen = EnvelopeSizeV1
      · subst he1
        have hne0 : (EnvelopeSizeV1 == 0) = false := by simp [hsz1_pos]
        have hne2 : (EnvelopeSizeV1 == EnvelopeSize) = false := by
          simp only [beq_eq_false_iff_ne]; exact hsz_ne.symm
        simp only [hne0, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          hne2, beq_self_eq_true]
        by_cases hv : version = RevealVersionV1
        · subst hv
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
            Bool.not_true, Bool.false_and, Except.ok.injEq, Prod.mk.injEq, hsz_ne.symm,
            false_and, false_or, true_and]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
          · intro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
        · have hne : (version != RevealVersionV1) = true := by
            simp only [bne_iff_ne]; exact hv
          simp [hne, hv, hsz_ne.symm]
      · have hne2 : (envLen == EnvelopeSize) = false := by
          simp only [beq_eq_false_iff_ne]; exact he2
        have hne1 : (envLen == EnvelopeSizeV1) = false := by
          simp only [beq_eq_false_iff_ne]; exact he1
        by_cases hz : envLen = 0
        · subst hz; simp [he2, he1]
        · have hz' : (envLen == 0) = false := by simp [hz]
          simp [hz', hne2, hne1, he2, he1]
  · have htx' : (txType != GhostRevealTxType) = true := by
      simp only [bne_iff_ne]; exact htx
    simp [htx', htx]

/-- Cross-language Rust↔Go equivalence for the 96-bit amount guard:
    AST-extracted Go `go_readAmount_ok` matches AST-extracted Rust `amount_is_valid`
    on every 32-byte word. -/
theorem readAmount_rust_go_equiv (w : List Nat) :
    go_readAmount_ok w = true ↔ (w.length = 32 ∧ Rust.amount_is_valid w = true) := by
  unfold go_readAmount_ok
  rw [Rust.amount_is_valid_iff]
  have h20 : Rust.AMOUNT_HIGH_BYTES = 20 := rfl
  rw [h20]
  by_cases hlen : w.length = 32
  · simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
    rw [List.all_eq_true]
    constructor
    · intro hall i hi _
      have hmem : w[i]'(by omega) ∈ w.take 20 := by
        have hidx : i < (w.take 20).length := by simp [hlen]; omega
        have hget : (w.take 20)[i]'hidx = w[i]'(by omega) := List.getElem_take
        rw [← hget]
        exact List.getElem_mem hidx
      have hok := hall _ hmem
      simp only [Bool.not_eq_true', bne_eq_false_iff_eq] at hok
      exact hok
    · intro hi b hmem
      obtain ⟨i, hi_len, rfl⟩ := List.getElem_of_mem hmem
      have hi20 : i < 20 := by
        have := List.length_take (i := 20) (l := w)
        omega
      have hget : (w.take 20)[i]'hi_len = w[i]'(by omega) := List.getElem_take
      rw [hget, hi i hi20 (by omega)]
      rfl
  · have hne : (w.length != 32) = true := by simp [hlen]
    simp [hne, hlen]

/-! ## 5. Escrow Slot Accounting & State-Transition Proofs (`core/ghostpriv/escrow.go`) -/

/-- Exact arithmetic characterization of AST-extracted `go_EscrowSlot_Balanced`. -/
theorem go_EscrowSlot_Balanced_iff (s : GoEscrowSlot) :
    go_EscrowSlot_Balanced s = true ↔
      (s.remaining + s.paid + s.recommitted + s.actionDebits + s.forfeited = s.out ∧
       s.out < U256_MOD) := by
  unfold go_EscrowSlot_Balanced u256AddOverflow
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
  constructor
  · intro h
    by_cases h1 : s.remaining ≥ U256_MOD
    · simp [h1] at h
    · simp only [h1, ↓reduceIte, Bool.not_false, Bool.and_true] at h
      by_cases h2 : s.remaining + s.paid ≥ U256_MOD
      · simp [h2] at h
      · simp only [h2, ↓reduceIte, Bool.not_false, Bool.and_true] at h
        by_cases h3 : s.remaining + s.paid + s.recommitted ≥ U256_MOD
        · simp [h3] at h
        · simp only [h3, ↓reduceIte, Bool.not_false, Bool.and_true] at h
          by_cases h4 : s.remaining + s.paid + s.recommitted + s.actionDebits ≥ U256_MOD
          · simp [h4] at h
          · simp only [h4, ↓reduceIte, Bool.not_false, Bool.and_true] at h
            by_cases h5 : s.remaining + s.paid + s.recommitted + s.actionDebits + s.forfeited ≥ U256_MOD
            · simp [h5] at h
            · simp only [h5, ↓reduceIte, Bool.not_false, Bool.and_true, Bool.true_and, beq_iff_eq] at h
              exact ⟨h, by omega⟩
  · intro ⟨hsum, hlt⟩
    have h1 : ¬(s.remaining ≥ U256_MOD) := by omega
    have h2 : ¬(s.remaining + s.paid ≥ U256_MOD) := by omega
    have h3 : ¬(s.remaining + s.paid + s.recommitted ≥ U256_MOD) := by omega
    have h4 : ¬(s.remaining + s.paid + s.recommitted + s.actionDebits ≥ U256_MOD) := by omega
    have h5 : ¬(s.remaining + s.paid + s.recommitted + s.actionDebits + s.forfeited ≥ U256_MOD) := by omega
    simp only [h1, h2, h3, h4, h5, ↓reduceIte, Bool.not_false, Bool.and_true, Bool.true_and, beq_iff_eq]
    exact hsum

private theorem vmax_lt_u256 : VMax < U256_MOD := by decide

/-- `go_OpenEscrowSlot` enforces `1 ≤ out ≤ VMax` and initializes a balanced open slot. -/
theorem go_OpenEscrowSlot_valid {out : Nat} {s : GoEscrowSlot}
    (hok : go_OpenEscrowSlot out = .ok s) :
    1 ≤ out ∧ out ≤ VMax ∧
    s.openFlag = true ∧ s.remaining = out ∧ s.out = out ∧
    go_EscrowSlot_Balanced s = true := by
  unfold go_OpenEscrowSlot at hok
  by_cases hz : out = 0
  · simp [hz] at hok
  · by_cases hgt : out > VMax
    · simp [hgt] at hok
    · have hz' : (out == 0) = false := by simp [hz]
      have hgt' : decide (out > VMax) = false := by simp [hgt]
      simp only [hz', hgt', Bool.or_self, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
      subst hok
      have hlt : out < U256_MOD := Nat.lt_of_le_of_lt (by omega) vmax_lt_u256
      refine ⟨by omega, by omega, rfl, rfl, rfl, ?_⟩
      rw [go_EscrowSlot_Balanced_iff]
      simp [hlt]

/-- `go_OpenEscrowSlot` rejects `out = 0` and any `out > VMax`. -/
theorem go_OpenEscrowSlot_rejects_out_of_range {out : Nat}
    (hbad : out = 0 ∨ VMax < out) :
    go_OpenEscrowSlot out = .error .amount := by
  unfold go_OpenEscrowSlot
  rcases hbad with rfl | hgt
  · simp
  · have : decide (out > VMax) = true := by simp [hgt]
    simp [this]

/-- `go_EscrowSlot_take` enforces `minVal ≤ amount ≤ remaining`, never underflows,
    and conserves `remaining' + amount = remaining` and `counter' = counter + amount`. -/
theorem go_EscrowSlot_take_exact {s : GoEscrowSlot} {amount minVal counter rem' ctr' : Nat}
    (hrem : s.remaining < U256_MOD)
    (hctr : counter + amount < U256_MOD)
    (hok : go_EscrowSlot_take s amount minVal counter = .ok (rem', ctr')) :
    minVal ≤ amount ∧ amount ≤ s.remaining ∧
    rem' + amount = s.remaining ∧ ctr' = counter + amount := by
  unfold go_EscrowSlot_take at hok
  by_cases hlt : amount < minVal
  · simp [hlt] at hok
  · by_cases hgt : amount > s.remaining
    · simp [hgt] at hok
    · simp only [hlt, hgt, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      rw [u256Sub_eq (by omega) hrem, u256Add_eq hctr]
      omega

/-- `go_EscrowSlot_take` refuses any attempt to debit more than `remaining` (no underflow). -/
theorem go_EscrowSlot_take_rejects_underflow (s : GoEscrowSlot) (amount minVal counter : Nat)
    (hgt : s.remaining < amount) :
    go_EscrowSlot_take s amount minVal counter = .error .amount := by
  unfold go_EscrowSlot_take
  have : decide (amount > s.remaining) = true := by simp [hgt]
  simp [this]

private theorem closeIfEmpty_fields (s : GoEscrowSlot) :
    (go_EscrowSlot_closeIfEmpty s).remaining = s.remaining ∧
    (go_EscrowSlot_closeIfEmpty s).out = s.out ∧
    (go_EscrowSlot_closeIfEmpty s).paid = s.paid ∧
    (go_EscrowSlot_closeIfEmpty s).recommitted = s.recommitted ∧
    (go_EscrowSlot_closeIfEmpty s).actionDebits = s.actionDebits ∧
    (go_EscrowSlot_closeIfEmpty s).forfeited = s.forfeited ∧
    (go_EscrowSlot_closeIfEmpty s).actionNonce = s.actionNonce ∧
    (s.openFlag = true → (go_EscrowSlot_closeIfEmpty s).openFlag = decide (s.remaining ≠ 0)) := by
  unfold go_EscrowSlot_closeIfEmpty go_EscrowSlot_close
  by_cases hz : s.remaining = 0
  · simp [hz]
  · have hne : (s.remaining == 0) = false := by simp [hz]
    simp [hne, hz]

/-- `go_PayEscrowSlot` preserves balance, conserves payout, never underflows, and auto-closes at 0. -/
theorem go_PayEscrowSlot_preserves {s s' : GoEscrowSlot} {amount : Nat}
    (hbal : go_EscrowSlot_Balanced s = true)
    (hok : go_PayEscrowSlot s amount = .ok s') :
    s.openFlag = true ∧
    1 ≤ amount ∧ amount ≤ s.remaining ∧
    s'.remaining + amount = s.remaining ∧
    s'.paid = s.paid + amount ∧
    s'.out = s.out ∧
    go_EscrowSlot_Balanced s' = true ∧
    s'.openFlag = decide (s'.remaining ≠ 0) := by
  have ⟨hsum, hlt⟩ := (go_EscrowSlot_Balanced_iff s).mp hbal
  unfold go_PayEscrowSlot at hok
  cases hopen : s.openFlag with
  | false => simp [hopen] at hok
  | true =>
    simp only [hopen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    cases htake : go_EscrowSlot_take s amount 1 s.paid with
    | error e => simp [htake] at hok
    | ok pair =>
      rcases pair with ⟨rem', paid'⟩
      simp only [htake, Except.ok.injEq] at hok
      have hamt_le : amount ≤ s.remaining := by
        unfold go_EscrowSlot_take at htake
        split at htake
        · simp at htake
        · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at *; omega
      have hte := go_EscrowSlot_take_exact (by omega) (by omega) htake
      subst hok
      have hcf := closeIfEmpty_fields { s with openFlag := true, remaining := rem', paid := paid' }
      refine ⟨rfl, hte.1, hte.2.1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcf.1]; exact hte.2.2.1
      · rw [hcf.2.2.1]; exact hte.2.2.2
      · rw [hcf.2.1]
      · rw [go_EscrowSlot_Balanced_iff, hcf.1, hcf.2.1, hcf.2.2.1, hcf.2.2.2.1, hcf.2.2.2.2.1,
          hcf.2.2.2.2.2.1]
        dsimp; omega
      · rw [hcf.1]; exact hcf.2.2.2.2.2.2.2 rfl

/-- `go_RecommitEscrowSlot` preserves balance, conserves recommit, never underflows, and auto-closes at 0. -/
theorem go_RecommitEscrowSlot_preserves {s s' : GoEscrowSlot} {amount : Nat}
    (hbal : go_EscrowSlot_Balanced s = true)
    (hok : go_RecommitEscrowSlot s amount = .ok s') :
    s.openFlag = true ∧
    1 ≤ amount ∧ amount ≤ s.remaining ∧
    s'.remaining + amount = s.remaining ∧
    s'.recommitted = s.recommitted + amount ∧
    s'.out = s.out ∧
    go_EscrowSlot_Balanced s' = true ∧
    s'.openFlag = decide (s'.remaining ≠ 0) := by
  have ⟨hsum, hlt⟩ := (go_EscrowSlot_Balanced_iff s).mp hbal
  unfold go_RecommitEscrowSlot at hok
  cases hopen : s.openFlag with
  | false => simp [hopen] at hok
  | true =>
    simp only [hopen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    cases htake : go_EscrowSlot_take s amount 1 s.recommitted with
    | error e => simp [htake] at hok
    | ok pair =>
      rcases pair with ⟨rem', rec'⟩
      simp only [htake, Except.ok.injEq] at hok
      have hamt_le : amount ≤ s.remaining := by
        unfold go_EscrowSlot_take at htake
        split at htake
        · simp at htake
        · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at *; omega
      have hte := go_EscrowSlot_take_exact (by omega) (by omega) htake
      subst hok
      have hcf := closeIfEmpty_fields { s with openFlag := true, remaining := rem', recommitted := rec' }
      refine ⟨rfl, hte.1, hte.2.1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcf.1]; exact hte.2.2.1
      · rw [hcf.2.2.2.1]; exact hte.2.2.2
      · rw [hcf.2.1]
      · rw [go_EscrowSlot_Balanced_iff, hcf.1, hcf.2.1, hcf.2.2.1, hcf.2.2.2.1, hcf.2.2.2.2.1,
          hcf.2.2.2.2.2.1]
        dsimp; omega
      · rw [hcf.1]; exact hcf.2.2.2.2.2.2.2 rfl

/-- `go_DebitEscrowSlot` preserves balance, guards nonce overflow, conserves debit, and auto-closes at 0. -/
theorem go_DebitEscrowSlot_preserves {s s' : GoEscrowSlot} {debit : Nat}
    (hbal : go_EscrowSlot_Balanced s = true)
    (hok : go_DebitEscrowSlot s debit = .ok s') :
    s.openFlag = true ∧
    s.actionNonce ≠ GO_U64_MAX ∧
    debit ≤ s.remaining ∧
    s'.remaining + debit = s.remaining ∧
    s'.actionDebits = s.actionDebits + debit ∧
    s'.actionNonce = s.actionNonce + 1 ∧
    s'.out = s.out ∧
    go_EscrowSlot_Balanced s' = true ∧
    s'.openFlag = decide (s'.remaining ≠ 0) := by
  have ⟨hsum, hlt⟩ := (go_EscrowSlot_Balanced_iff s).mp hbal
  unfold go_DebitEscrowSlot at hok
  cases hopen : s.openFlag with
  | false => simp [hopen] at hok
  | true =>
    simp only [hopen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hnonce : s.actionNonce = GO_U64_MAX
    · simp [hnonce] at hok
    · have hne : (s.actionNonce == GO_U64_MAX) = false := by simp [hnonce]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok
      cases htake : go_EscrowSlot_take s debit 0 s.actionDebits with
      | error e => simp [htake] at hok
      | ok pair =>
        rcases pair with ⟨rem', deb'⟩
        simp only [htake, Except.ok.injEq] at hok
        have hdeb_le : debit ≤ s.remaining := by
          unfold go_EscrowSlot_take at htake
          split at htake
          · simp at htake
          · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at *; omega
        have hte := go_EscrowSlot_take_exact (by omega) (by omega) htake
        subst hok
        have hcf := closeIfEmpty_fields
          { s with openFlag := true, remaining := rem', actionDebits := deb', actionNonce := s.actionNonce + 1 }
        refine ⟨rfl, hnonce, hte.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hcf.1]; exact hte.2.2.1
        · rw [hcf.2.2.2.2.1]; exact hte.2.2.2
        · rw [hcf.2.2.2.2.2.2.1]
        · rw [hcf.2.1]
        · rw [go_EscrowSlot_Balanced_iff, hcf.1, hcf.2.1, hcf.2.2.1, hcf.2.2.2.1, hcf.2.2.2.2.1,
            hcf.2.2.2.2.2.1]
          dsimp; omega
        · rw [hcf.1]; exact hcf.2.2.2.2.2.2.2 rfl

/-- `go_CloseEscrowSlot` forfeits the entire remaining balance, closes the slot, and preserves balance. -/
theorem go_CloseEscrowSlot_preserves {s s' : GoEscrowSlot}
    (hbal : go_EscrowSlot_Balanced s = true)
    (hok : go_CloseEscrowSlot s = .ok s') :
    s.openFlag = true ∧
    s'.openFlag = false ∧
    s'.remaining = 0 ∧
    s'.forfeited = s.forfeited + s.remaining ∧
    s'.out = s.out ∧
    go_EscrowSlot_Balanced s' = true := by
  have ⟨hsum, hlt⟩ := (go_EscrowSlot_Balanced_iff s).mp hbal
  unfold go_CloseEscrowSlot go_EscrowSlot_close at hok
  cases hopen : s.openFlag with
  | false => simp [hopen] at hok
  | true =>
    simp only [hopen, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
    subst hok
    have hadd : u256Add s.forfeited s.remaining = s.forfeited + s.remaining :=
      u256Add_eq (by omega)
    refine ⟨rfl, rfl, rfl, hadd, rfl, ?_⟩
    rw [go_EscrowSlot_Balanced_iff]
    dsimp [hadd]
    rw [hadd]
    omega

/-- Once closed, every escrow mutation refuses with `EscrowError.closed`. -/
theorem go_EscrowSlot_closed_immutable {s : GoEscrowSlot} (hclosed : s.openFlag = false)
    (amount : Nat) :
    go_PayEscrowSlot s amount = .error .closed ∧
    go_RecommitEscrowSlot s amount = .error .closed ∧
    go_DebitEscrowSlot s amount = .error .closed ∧
    go_CloseEscrowSlot s = .error .closed := by
  simp [go_PayEscrowSlot, go_RecommitEscrowSlot, go_DebitEscrowSlot, go_CloseEscrowSlot, hclosed]

inductive EscrowOp where
  | pay (amount : Nat)
  | recommit (amount : Nat)
  | debit (amount : Nat)
  | close
  deriving Repr, DecidableEq

def applyEscrowOp (s : GoEscrowSlot) : EscrowOp → Except EscrowError GoEscrowSlot
  | .pay a => go_PayEscrowSlot s a
  | .recommit a => go_RecommitEscrowSlot s a
  | .debit a => go_DebitEscrowSlot s a
  | .close => go_CloseEscrowSlot s

def runEscrowTrace (s : GoEscrowSlot) : List EscrowOp → Except EscrowError GoEscrowSlot
  | [] => .ok s
  | op :: ops => do
      let s' ← applyEscrowOp s op
      runEscrowTrace s' ops

/-- Multi-step escrow trace invariance: every accepted sequence of pay, recommit,
    debit, and close operations starting from an opened slot keeps `go_EscrowSlot_Balanced`,
    fixes `out`, and monotonically decreases `remaining` without underflow. -/
theorem go_EscrowSlot_trace_invariant :
    ∀ (ops : List EscrowOp) {s s' : GoEscrowSlot},
      go_EscrowSlot_Balanced s = true →
      runEscrowTrace s ops = .ok s' →
      go_EscrowSlot_Balanced s' = true ∧ s'.out = s.out ∧ s'.remaining ≤ s.remaining := by
  intro ops
  induction ops with
  | nil =>
    intro s s' hbal hrun
    simp only [runEscrowTrace, Except.ok.injEq] at hrun
    subst hrun
    exact ⟨hbal, rfl, Nat.le_refl _⟩
  | cons op ops ih =>
    intro s s' hbal hrun
    simp only [runEscrowTrace, bind, Except.bind] at hrun
    cases hop : applyEscrowOp s op with
    | error e => simp [hop] at hrun
    | ok s1 =>
      simp only [hop] at hrun
      have hstep : go_EscrowSlot_Balanced s1 = true ∧ s1.out = s.out ∧ s1.remaining ≤ s.remaining := by
        cases op with
        | pay a =>
          have h := go_PayEscrowSlot_preserves hbal hop
          exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.1, by omega⟩
        | recommit a =>
          have h := go_RecommitEscrowSlot_preserves hbal hop
          exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.1, by omega⟩
        | debit a =>
          have h := go_DebitEscrowSlot_preserves hbal hop
          exact ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.1, by omega⟩
        | close =>
          have h := go_CloseEscrowSlot_preserves hbal hop
          exact ⟨h.2.2.2.2.2, h.2.2.2.2.1, by omega⟩
      have htail := ih hstep.1 hrun
      exact ⟨htail.1, htail.2.1.trans hstep.2.1, Nat.le_trans htail.2.2 hstep.2.2⟩

end Ghost.CodeProofs.Go

#print axioms Ghost.CodeProofs.Go.go_BlockReward_loop_eq_hornerRec
#print axioms Ghost.CodeProofs.Go.go_BlockReward_formula
#print axioms Ghost.CodeProofs.Go.go_BlockReward_zero
#print axioms Ghost.CodeProofs.Go.go_BlockReward_tail_floor
#print axioms Ghost.CodeProofs.Go.go_BlockReward_one
#print axioms Ghost.CodeProofs.Go.go_BlockReward_tail_after_six
#print axioms Ghost.CodeProofs.Go.go_BlockReward_monotone
#print axioms Ghost.CodeProofs.Go.go_BlockReward_upper_bound
#print axioms Ghost.CodeProofs.Go.go_CheckTimestamp_iff
#print axioms Ghost.CodeProofs.Go.go_CheckTimestamp_strict_monotone
#print axioms Ghost.CodeProofs.Go.go_CheckTimestamp_future_ceiling
#print axioms Ghost.CodeProofs.Go.go_CheckTimestamp_rejects_equal_parent
#print axioms Ghost.CodeProofs.Go.go_CheckTimestamp_rejects_overflow
#print axioms Ghost.CodeProofs.Go.timestamp_guard_rust_go_equiv
#print axioms Ghost.CodeProofs.Go.go_CoverGas_conservation
#print axioms Ghost.CodeProofs.Go.go_CoverGas_refuses_short_fee
#print axioms Ghost.CodeProofs.Go.go_CoverGas_refuses_negative_beta
#print axioms Ghost.CodeProofs.Go.go_WindowFeeGas_conservation
#print axioms Ghost.CodeProofs.Go.go_WindowFeeGas_self_cover
#print axioms Ghost.CodeProofs.Go.go_WindowStart_bounds
#print axioms Ghost.CodeProofs.Go.go_DecodeRevealDispatch_iff
#print axioms Ghost.CodeProofs.Go.readAmount_rust_go_equiv
#print axioms Ghost.CodeProofs.Go.go_EscrowSlot_Balanced_iff
#print axioms Ghost.CodeProofs.Go.go_OpenEscrowSlot_valid
#print axioms Ghost.CodeProofs.Go.go_OpenEscrowSlot_rejects_out_of_range
#print axioms Ghost.CodeProofs.Go.go_EscrowSlot_take_exact
#print axioms Ghost.CodeProofs.Go.go_EscrowSlot_take_rejects_underflow
#print axioms Ghost.CodeProofs.Go.go_PayEscrowSlot_preserves
#print axioms Ghost.CodeProofs.Go.go_RecommitEscrowSlot_preserves
#print axioms Ghost.CodeProofs.Go.go_DebitEscrowSlot_preserves
#print axioms Ghost.CodeProofs.Go.go_CloseEscrowSlot_preserves
#print axioms Ghost.CodeProofs.Go.go_EscrowSlot_closed_immutable
#print axioms Ghost.CodeProofs.Go.go_EscrowSlot_trace_invariant
