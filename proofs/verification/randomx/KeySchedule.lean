import RandomXLayout

namespace Ghost.RandomX

/-- Mathematical model of `SeedHeight(h, e, l)` from `consensus/randomx/key.go`. -/
def seedHeight (e l h : Nat) : Nat :=
  if h ≤ e + l then 0
  else ((h - l - 1) / e) * e

/-- Default schedule using `DefaultEpochLength = 8192` and `DefaultKeyLag = 256`. -/
def defaultSeedHeight (h : Nat) : Nat :=
  seedHeight defaultEpochLength defaultKeyLag h

/-- Exact 64-bit unsigned bitwise formula matching Go's `(h - l - 1) &^ (e - 1)`. -/
def seedHeightMask64 (e l h : UInt64) : UInt64 :=
  if h ≤ e + l then 0
  else (h - l - 1) &&& ~~~(e - 1)

/-- Model of `protectRecent` in `consensus/randomx/key.go`: up to two canonical seed heights. -/
def recentHeights (e l tip : Nat) : List Nat :=
  let current := seedHeight e l (tip + 1)
  if current < e then [current] else [current, current - e]

theorem seedHeight_initial_window (e l h : Nat) (hw : h ≤ e + l) :
    seedHeight e l h = 0 := by
  unfold seedHeight
  simp [hw]

theorem seedHeight_genesis (e l : Nat) :
    seedHeight e l 0 = 0 := by
  exact seedHeight_initial_window e l 0 (Nat.zero_le _)

theorem seedHeight_mul_epoch (e l h : Nat) :
    e ∣ seedHeight e l h := by
  unfold seedHeight
  split
  · exact Nat.dvd_zero e
  · exact ⟨(h - l - 1) / e, Nat.mul_comm _ e⟩

theorem seedHeight_eq_epoch_mul {e l q h : Nat} (he : 0 < e) (hq : 1 ≤ q)
    (hlo : q * e + l + 1 ≤ h) (hhi : h ≤ (q + 1) * e + l) :
    seedHeight e l h = q * e := by
  have hgt : ¬(h ≤ e + l) := by
    have : e ≤ q * e := by
      calc
        e = 1 * e := (Nat.one_mul e).symm
        _ ≤ q * e := Nat.mul_le_mul_right e hq
    omega
  unfold seedHeight
  simp only [hgt, ↓reduceIte]
  have hdiv : (h - l - 1) / e = q := by
    have hsubLo : q * e ≤ h - l - 1 := by omega
    have hsubHi : h - l - 1 < (q + 1) * e := by
      have : (q + 1) * e = q * e + e := Nat.succ_mul q e
      omega
    have h1 : q ≤ (h - l - 1) / e := by
      rw [Nat.le_div_iff_mul_le he]
      exact hsubLo
    have h2 : (h - l - 1) / e < q + 1 := by
      rw [Nat.div_lt_iff_lt_mul he]
      exact hsubHi
    omega
  rw [hdiv]

theorem seedHeight_boundary_first {e l : Nat} (he : 0 < e) :
    seedHeight e l (e + l) = 0 ∧ seedHeight e l (e + l + 1) = e := by
  constructor
  · exact seedHeight_initial_window e l (e + l) (Nat.le_refl _)
  · have h := seedHeight_eq_epoch_mul (e := e) (l := l) (q := 1) (h := e + l + 1) he (Nat.le_refl 1)
      (by simp) (by
        have : (1 + 1) * e = e + e := by omega
        omega)
    simpa using h

theorem seedHeight_boundary_transition {e l q : Nat} (he : 0 < e) (hq : 1 ≤ q) :
    seedHeight e l (q * e + l) = (q - 1) * e ∧ seedHeight e l (q * e + l + 1) = q * e := by
  constructor
  · cases q with
    | zero => omega
    | succ q' =>
      cases q' with
      | zero =>
        simp only [Nat.reduceAdd, Nat.one_mul, Nat.sub_self, Nat.zero_mul]
        exact seedHeight_initial_window e l (e + l) (Nat.le_refl _)
      | succ k =>
        have hq' : 1 ≤ k + 1 := by omega
        have h := seedHeight_eq_epoch_mul (e := e) (l := l) (q := k + 1) (h := (k + 2) * e + l) he hq'
          (by
            have h1 : (k + 2) * e = (k + 1) * e + e := Nat.succ_mul (k + 1) e
            omega)
          (Nat.le_refl _)
        simpa [Nat.add_sub_cancel] using h
  · exact seedHeight_eq_epoch_mul he hq (Nat.le_refl _) (by
      have : (q + 1) * e = q * e + e := Nat.succ_mul q e
      omega)

theorem seedHeight_transition_iff {e l h : Nat} (he : 0 < e) (hh : 0 < h) :
    seedHeight e l h ≠ seedHeight e l (h - 1) ↔ ∃ q, 1 ≤ q ∧ h = q * e + l + 1 := by
  constructor
  · intro hne
    by_cases hle : h ≤ e + l
    · have h1 := seedHeight_initial_window e l h hle
      have h2 := seedHeight_initial_window e l (h - 1) (by omega)
      exact False.elim (hne (by rw [h1, h2]))
    · have hgt : e + l < h := by omega
      by_cases hfirst : h = e + l + 1
      · exact ⟨1, Nat.le_refl 1, by simp [hfirst]⟩
      · have hprevGt : e + l < h - 1 := by omega
        have h1 : seedHeight e l h = ((h - l - 1) / e) * e := by
          unfold seedHeight
          simp [hle]
        have h2 : seedHeight e l (h - 1) = ((h - 1 - l - 1) / e) * e := by
          unfold seedHeight
          have : ¬(h - 1 ≤ e + l) := by omega
          simp [this]
        have hdivNe : (h - l - 1) / e ≠ (h - 1 - l - 1) / e := by
          intro heq
          apply hne
          rw [h1, h2, heq]
        have hmod : (h - l - 1) % e = 0 := by
          cases hrem : (h - l - 1) % e with
          | zero => rfl
          | succ r =>
            exfalso
            let a := h - l - 1
            have ha : h - 1 - l - 1 = a - 1 := by omega
            have hrem' : a % e = r + 1 := hrem
            have hdm : a = e * (a / e) + a % e := (Nat.div_add_mod a e).symm
            have hlt : a % e < e := Nat.mod_lt a he
            have hlo : (a / e) * e ≤ a - 1 := by
              have : e * (a / e) = (a / e) * e := Nat.mul_comm e (a / e)
              omega
            have hhi : a - 1 < ((a / e) + 1) * e := by
              have : ((a / e) + 1) * e = e * (a / e) + e := by
                rw [Nat.succ_mul, Nat.mul_comm]
              omega
            have hdiv1 : a / e ≤ (a - 1) / e := by
              rw [Nat.le_div_iff_mul_le he]
              exact hlo
            have hdiv2 : (a - 1) / e < a / e + 1 := by
              rw [Nat.div_lt_iff_lt_mul he]
              exact hhi
            have : (a - 1) / e = a / e := by omega
            exact hdivNe (by rw [ha, this])
        refine ⟨(h - l - 1) / e, ?_, ?_⟩
        · have : e ≤ h - l - 1 := by omega
          rw [Nat.le_div_iff_mul_le he, Nat.one_mul]
          exact this
        · have hdm := Nat.div_add_mod (h - l - 1) e
          rw [hmod, Nat.add_zero, Nat.mul_comm] at hdm
          omega
  · rintro ⟨q, hq, rfl⟩
    have ⟨hprev, hcurr⟩ := seedHeight_boundary_transition (e := e) (l := l) (q := q) he hq
    rw [Nat.add_sub_cancel, hcurr, hprev]
    have hlt : (q - 1) * e < q * e := by
      have : q * e = (q - 1) * e + e := by
        cases q with
        | zero => omega
        | succ k => simp [Nat.add_mul]
      omega
    omega

theorem seedHeight_step_dichotomy {e l : Nat} (he : 0 < e) (h : Nat) :
    seedHeight e l (h + 1) = seedHeight e l h ∨
    seedHeight e l (h + 1) = seedHeight e l h + e := by
  by_cases heq : seedHeight e l (h + 1) = seedHeight e l h
  · exact Or.inl heq
  · right
    have htr := (seedHeight_transition_iff (e := e) (l := l) (h := h + 1) he (Nat.succ_pos h)).mp
      (by simpa using heq)
    rcases htr with ⟨q, hq, hEq⟩
    have hh : h = q * e + l := by omega
    have ⟨hprev, hcurr⟩ := seedHeight_boundary_transition (e := e) (l := l) (q := q) he hq
    rw [hEq, hh, hcurr, hprev]
    cases q with
    | zero => omega
    | succ k => simp [Nat.add_mul]

theorem seedHeight_mono {e l : Nat} (he : 0 < e) {h₁ h₂ : Nat} (hle : h₁ ≤ h₂) :
    seedHeight e l h₁ ≤ seedHeight e l h₂ := by
  induction h₂ with
  | zero =>
    have : h₁ = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ k ih =>
    by_cases hEq : h₁ = k + 1
    · subst hEq
      exact Nat.le_refl _
    · have hle' : h₁ ≤ k := by omega
      have hstep := seedHeight_step_dichotomy (l := l) he k
      have hk := ih hle'
      rcases hstep with hs | hs <;> omega

theorem seedHeight_le_height (e l h : Nat) :
    seedHeight e l h ≤ h := by
  unfold seedHeight
  split
  · exact Nat.zero_le h
  · have hmul : ((h - l - 1) / e) * e ≤ h - l - 1 := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le (h - l - 1) e
    omega

theorem seedHeight_strict_ancestor {e l h : Nat} (hh : 0 < h) :
    seedHeight e l h < h := by
  unfold seedHeight
  split
  · exact hh
  · have hmul : ((h - l - 1) / e) * e ≤ h - l - 1 := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le (h - l - 1) e
    omega

theorem seedHeight_only_genesis_self (e l h : Nat) :
    seedHeight e l h = h ↔ h = 0 := by
  constructor
  · intro heq
    cases h with
    | zero => rfl
    | succ k =>
      have hlt := seedHeight_strict_ancestor (e := e) (l := l) (h := k + 1) (Nat.succ_pos k)
      change seedHeight e l (k + 1) = k + 1 at heq
      omega
  · rintro rfl
    exact seedHeight_genesis e l

theorem seedHeight_lag_bounds {e l h : Nat} (he : 0 < e) (hgt : e + l < h) :
    seedHeight e l h + l + 1 ≤ h ∧ h ≤ seedHeight e l h + e + l := by
  have hnot : ¬(h ≤ e + l) := by omega
  unfold seedHeight
  simp only [hnot, ↓reduceIte]
  have hdm := Nat.div_add_mod (h - l - 1) e
  have hlt := Nat.mod_lt (h - l - 1) he
  rw [Nat.mul_comm] at hdm
  omega

theorem seedHeight_no_same_epoch_grinding {e l h : Nat} (he : 0 < e) (hgt : e + l < h) :
    seedHeight e l (seedHeight e l h) < seedHeight e l h ∧
    seedHeight e l h + l + 1 ≤ h := by
  have hbounds := seedHeight_lag_bounds he hgt
  have hsPos : 0 < seedHeight e l h := by
    have hnot : ¬(h ≤ e + l) := by omega
    unfold seedHeight
    simp only [hnot, ↓reduceIte]
    have hge : 1 ≤ (h - l - 1) / e := by
      rw [Nat.le_div_iff_mul_le he, Nat.one_mul]
      omega
    exact Nat.mul_pos hge he
  exact ⟨seedHeight_strict_ancestor hsPos, hbounds.1⟩

theorem seedHeight_same_epoch_of_between {e l h₁ h₂ h : Nat} (he : 0 < e)
    (hsame : seedHeight e l h₁ = seedHeight e l h₂) (hlo : h₁ ≤ h) (hhi : h ≤ h₂) :
    seedHeight e l h = seedHeight e l h₁ := by
  have h1 := seedHeight_mono (l := l) he hlo
  have h2 := seedHeight_mono (l := l) he hhi
  omega

theorem seedHeight_walk_bound {e l h : Nat} (he : 0 < e) (hgt : e + l < h) :
    l + 1 ≤ h - seedHeight e l h ∧ h - seedHeight e l h ≤ e + l := by
  have hb := seedHeight_lag_bounds he hgt
  omega

private theorem testBit_mul_div_two_pow (n k i : Nat) :
    ((n / 2 ^ k) * 2 ^ k).testBit i = (decide (k ≤ i) && n.testBit i) := by
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
  by_cases hi : k ≤ i
  · simp [hi, Nat.testBit_div_two_pow]
  · simp [hi]

private theorem bv64_and_not_mask (bv : BitVec 64) (k : Nat) :
    (bv &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1))).toNat = (bv.toNat / 2 ^ k) * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_mul_div_two_pow]
  by_cases hi : i < 64
  · change (bv &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1))).getLsbD i = (decide (k ≤ i) && bv.getLsbD i)
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases hki : k ≤ i
    · have hnotlt : ¬(i < k) := by omega
      simp [hki, hnotlt]
    · have hlt : i < k := by omega
      simp [hki, hlt]
  · have hge : 64 ≤ i := by omega
    have h1 : (bv &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1))).toNat < 2 ^ 64 := BitVec.isLt _
    have h2 : bv.toNat < 2 ^ 64 := BitVec.isLt _
    have htb1 : (bv &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1))).toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hge))
    have htb2 : bv.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) hge))
    rw [htb1, htb2]
    simp

theorem seedHeight_pow2_eq_bitmask {k : Nat} (hk : k < 64) (l h : UInt64)
    (hsum : 2 ^ k + l.toNat < 2 ^ 64) :
    let e := UInt64.ofNat (2 ^ k)
    (seedHeightMask64 e l h).toNat = seedHeight (2 ^ k) l.toNat h.toNat := by
  intro e
  have hePowLt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  have heNat : e.toNat = 2 ^ k := by
    change (2 ^ k) % 2 ^ 64 = 2 ^ k
    exact Nat.mod_eq_of_lt hePowLt
  have hePos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hsumNat : (e + l).toNat = 2 ^ k + l.toNat := by
    rw [UInt64.toNat_add, heNat]
    exact Nat.mod_eq_of_lt hsum
  unfold seedHeightMask64 seedHeight
  by_cases hle : h ≤ e + l
  · have hleNat : h.toNat ≤ 2 ^ k + l.toNat := by
      have : h.toNat ≤ (e + l).toNat := hle
      omega
    simp [hle, hleNat]
  · have hgtNat : 2 ^ k + l.toNat < h.toNat := by
      have hnot : ¬(h.toNat ≤ (e + l).toNat) := hle
      omega
    have hnotNat : ¬(h.toNat ≤ 2 ^ k + l.toNat) := by omega
    simp only [hle, hnotNat, ↓reduceIte]
    have h1 : (h - l).toNat = h.toNat - l.toNat := by
      rw [UInt64.toNat_sub_of_le]
      change l.toNat ≤ h.toNat
      omega
    have h2 : (h - l - 1).toNat = h.toNat - l.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le]
      · rw [h1]; rfl
      · change (1 : UInt64).toNat ≤ (h - l).toNat
        rw [h1]
        change 1 ≤ h.toNat - l.toNat
        omega
    have heSub : (e - 1).toBitVec = BitVec.ofNat 64 (2 ^ k - 1) := by
      apply BitVec.eq_of_toNat_eq
      have hsubNat : (e - 1).toNat = 2 ^ k - 1 := by
        rw [UInt64.toNat_sub_of_le]
        · rw [heNat]; rfl
        · change (1 : UInt64).toNat ≤ e.toNat
          rw [heNat]
          change 1 ≤ 2 ^ k
          omega
      change (e - 1).toNat = (2 ^ k - 1) % 2 ^ 64
      rw [hsubNat, Nat.mod_eq_of_lt (by omega)]
    have hmask : ((h - l - 1) &&& ~~~(e - 1)).toNat =
        ((h - l - 1).toBitVec &&& ~~~(e - 1).toBitVec).toNat := rfl
    rw [hmask, heSub, bv64_and_not_mask (h - l - 1).toBitVec k]
    change ((h - l - 1).toNat / 2 ^ k) * 2 ^ k = ((h.toNat - l.toNat - 1) / 2 ^ k) * 2 ^ k
    rw [h2]

theorem defaultSeedHeight_eq_mask64 (h : UInt64) :
    (seedHeightMask64 (UInt64.ofNat defaultEpochLength) (UInt64.ofNat defaultKeyLag) h).toNat =
      defaultSeedHeight h.toNat := by
  have hk : defaultEpochBits < 64 := by decide
  have he : defaultEpochLength = 2 ^ defaultEpochBits := by decide
  have hl : (UInt64.ofNat defaultKeyLag).toNat = defaultKeyLag := by decide
  have hsum : 2 ^ defaultEpochBits + (UInt64.ofNat defaultKeyLag).toNat < 2 ^ 64 := by decide
  have hmain := seedHeight_pow2_eq_bitmask hk (UInt64.ofNat defaultKeyLag) h hsum
  unfold defaultSeedHeight
  rw [he, ← hl]
  exact hmain

theorem recentHeights_covers_tip_and_next {e l : Nat} (he : 0 < e) (tip : Nat) :
    seedHeight e l tip ∈ recentHeights e l tip ∧
    seedHeight e l (tip + 1) ∈ recentHeights e l tip ∧
    (recentHeights e l tip).length ≤ maxRecentKeys ∧
    (recentHeights e l tip).Nodup := by
  unfold recentHeights
  have hstep := seedHeight_step_dichotomy (l := l) he tip
  by_cases hlt : seedHeight e l (tip + 1) < e
  · simp only [hlt, ↓reduceIte]
    have hEq : seedHeight e l tip = seedHeight e l (tip + 1) := by
      rcases hstep with h1 | h2
      · exact h1.symm
      · omega
    refine ⟨by simp [hEq], by simp, by simp [maxRecentKeys], by simp⟩
  · simp only [hlt, ↓reduceIte]
    have hmemTip : seedHeight e l tip ∈ [seedHeight e l (tip + 1), seedHeight e l (tip + 1) - e] := by
      rcases hstep with h1 | h2
      · simp [h1]
      · have : seedHeight e l (tip + 1) - e = seedHeight e l tip := by omega
        simp [this]
    refine ⟨hmemTip, by simp, by simp [maxRecentKeys], ?_⟩
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    omega

theorem defaultSchedule_boundaries :
    defaultEpochLength = 2 ^ defaultEpochBits ∧
    defaultKeyLag = 2 ^ defaultKeyLagBits ∧
    defaultSeedHeight 0 = 0 ∧
    defaultSeedHeight 8448 = 0 ∧
    defaultSeedHeight 8449 = 8192 ∧
    defaultSeedHeight 16640 = 8192 ∧
    defaultSeedHeight 16641 = 16384 := by
  decide

end Ghost.RandomX

#print axioms Ghost.RandomX.seedHeight_initial_window
#print axioms Ghost.RandomX.seedHeight_genesis
#print axioms Ghost.RandomX.seedHeight_mul_epoch
#print axioms Ghost.RandomX.seedHeight_eq_epoch_mul
#print axioms Ghost.RandomX.seedHeight_boundary_first
#print axioms Ghost.RandomX.seedHeight_boundary_transition
#print axioms Ghost.RandomX.seedHeight_transition_iff
#print axioms Ghost.RandomX.seedHeight_step_dichotomy
#print axioms Ghost.RandomX.seedHeight_mono
#print axioms Ghost.RandomX.seedHeight_le_height
#print axioms Ghost.RandomX.seedHeight_strict_ancestor
#print axioms Ghost.RandomX.seedHeight_only_genesis_self
#print axioms Ghost.RandomX.seedHeight_lag_bounds
#print axioms Ghost.RandomX.seedHeight_no_same_epoch_grinding
#print axioms Ghost.RandomX.seedHeight_same_epoch_of_between
#print axioms Ghost.RandomX.seedHeight_walk_bound
#print axioms Ghost.RandomX.seedHeight_pow2_eq_bitmask
#print axioms Ghost.RandomX.defaultSeedHeight_eq_mask64
#print axioms Ghost.RandomX.recentHeights_covers_tip_and_next
#print axioms Ghost.RandomX.defaultSchedule_boundaries
