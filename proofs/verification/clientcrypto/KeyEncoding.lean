import Std
import ClientCryptoLayout
import DomainSeparation

namespace Ghost.ClientCrypto

def secretSpace : Nat := 2 ^ (secretBytes * 8)

-- 24-word encoding: 256-bit secret || 8-bit check, read as 24 base-2048 indices.
def encodeWords (checkFn : Nat → Nat) (s : Nat) : List Nat :=
  encodeRadix wordlistLen wordCount (s * 256 + checkFn s)

def decodeWords (checkFn : Nat → Nat) (ws : List Nat) : Option Nat :=
  if ws.length = wordCount ∧ ValidDigits wordlistLen ws then
    if checkFn (decodeRadix wordlistLen ws / 256) = decodeRadix wordlistLen ws % 256 then
      some (decodeRadix wordlistLen ws / 256)
    else
      none
  else
    none

-- Bit flip at bit position `k` (0 = least significant bit).
def flipBit (n k : Nat) : Nat :=
  if (n / 2 ^ k) % 2 = 0 then n + 2 ^ k else n - 2 ^ k

-- 21-group (84-digit) encoding: 80 secret decimal digits || 4 check digits.
def encodeDigits (checkGroupFn : List Nat → Nat) (s : Nat) : List Nat :=
  let body := encodeRadix 10 secretDigits s
  body ++ encodeRadix 10 digitGroupSize (checkGroupFn body)

def decodeDigits (checkGroupFn : List Nat → Nat) (ds : List Nat) : Option Nat :=
  if ds.length = totalDigits ∧ ValidDigits 10 ds then
    if decodeRadix 10 (ds.drop secretDigits) = checkGroupFn (ds.take secretDigits) then
      if decodeRadix 10 (ds.take secretDigits) < secretSpace then
        some (decodeRadix 10 (ds.take secretDigits))
      else
        none
    else
      none
  else
    none

-- Digit-count format selector (`KeyFormat::from_digit_count` in `key.rs`).
def fromDigitCount (digits : Nat) : Option Unit :=
  if digits = totalDigits then some () else none

-- Wallet seed word parser (`WalletSeed::from_words` in `account.rs`): accepts
-- 24 words passing the seed check only if they fail the Phantom Key check.
def acceptSeed (seedCheck keyCheck : Nat → Nat) (ws : List Nat) : Option Nat :=
  match decodeWords seedCheck ws with
  | none => none
  | some s => if decodeWords keyCheck ws = none then some s else none

theorem word_bit_width : wordCount * wordBits = secretBytes * 8 + 8 := by decide

theorem word_radix_capacity : wordlistLen ^ wordCount = secretSpace * 256 := by decide +kernel

theorem digit_capacity_minimal :
    10 ^ (secretDigits - digitGroupSize) < secretSpace ∧ secretSpace < 10 ^ secretDigits := by
  decide +kernel

theorem encodeWords_length (checkFn : Nat → Nat) (s : Nat) :
    (encodeWords checkFn s).length = wordCount :=
  encodeRadix_length wordlistLen wordCount _

theorem encodeWords_valid (checkFn : Nat → Nat) (s : Nat) :
    ValidDigits wordlistLen (encodeWords checkFn s) :=
  encodeRadix_valid (by decide) wordCount _

private theorem packed_lt_capacity {s c : Nat} (hs : s < secretSpace) (hc : c < 256) :
    s * 256 + c < wordlistLen ^ wordCount := by
  rw [word_radix_capacity]
  omega

theorem decodeWords_encodeWords {checkFn : Nat → Nat} (hchk : ∀ x, checkFn x < 256)
    {s : Nat} (hs : s < secretSpace) :
    decodeWords checkFn (encodeWords checkFn s) = some s := by
  have hlen : (encodeWords checkFn s).length = wordCount := encodeWords_length checkFn s
  have hval : ValidDigits wordlistLen (encodeWords checkFn s) := encodeWords_valid checkFn s
  have hlt : s * 256 + checkFn s < wordlistLen ^ wordCount := packed_lt_capacity hs (hchk s)
  have hdec : decodeRadix wordlistLen (encodeWords checkFn s) = s * 256 + checkFn s :=
    decodeRadix_encodeRadix (by decide) hlt
  have hdiv : (s * 256 + checkFn s) / 256 = s := by
    rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (hchk s), Nat.add_zero]
  have hmod : (s * 256 + checkFn s) % 256 = checkFn s := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (hchk s)]
  unfold decodeWords
  rw [if_pos ⟨hlen, hval⟩, hdec, hdiv, hmod, if_pos rfl]

theorem encodeWords_injective {checkFn : Nat → Nat} (hchk : ∀ x, checkFn x < 256)
    {s₁ s₂ : Nat} (hs₁ : s₁ < secretSpace) (hs₂ : s₂ < secretSpace)
    (heq : encodeWords checkFn s₁ = encodeWords checkFn s₂) : s₁ = s₂ := by
  have h := congrArg (decodeWords checkFn) heq
  rw [decodeWords_encodeWords hchk hs₁, decodeWords_encodeWords hchk hs₂] at h
  exact Option.some.inj h

theorem decodeWords_iff {checkFn : Nat → Nat} (hchk : ∀ x, checkFn x < 256)
    (ws : List Nat) (s : Nat) :
    decodeWords checkFn ws = some s ↔ s < secretSpace ∧ ws = encodeWords checkFn s := by
  constructor
  · intro h
    unfold decodeWords at h
    split at h
    · rename_i hok
      rcases hok with ⟨hlen, hval⟩
      split at h
      · rename_i hmatch
        have hs_eq : decodeRadix wordlistLen ws / 256 = s := Option.some.inj h
        have hlt : decodeRadix wordlistLen ws < secretSpace * 256 := by
          rw [← word_radix_capacity, ← hlen]
          exact decodeRadix_lt hval
        have hs_lt : s < secretSpace := by
          rw [← hs_eq]
          exact (Nat.div_lt_iff_lt_mul (by decide)).2 hlt
        have hpacked : decodeRadix wordlistLen ws = s * 256 + checkFn s := by
          have hdm := Nat.div_add_mod (decodeRadix wordlistLen ws) 256
          rw [hs_eq] at hmatch hdm
          rw [← hmatch] at hdm
          rw [Nat.mul_comm] at hdm
          exact hdm.symm
        have hws : ws = encodeWords checkFn s := by
          have hre := encodeRadix_decodeRadix (by decide) hval
          rw [hlen, hpacked] at hre
          exact hre.symm
        exact ⟨hs_lt, hws⟩
      · exact Option.noConfusion h
    · exact Option.noConfusion h
  · intro ⟨hs, hws⟩
    rw [hws]
    exact decodeWords_encodeWords hchk hs

theorem word_checksum_unique {checkFn : Nat → Nat}
    {s c : Nat} (hs : s < secretSpace) (hc : c < 256) :
    decodeWords checkFn (encodeRadix wordlistLen wordCount (s * 256 + c)) = some s ↔
      c = checkFn s := by
  have hlen : (encodeRadix wordlistLen wordCount (s * 256 + c)).length = wordCount :=
    encodeRadix_length wordlistLen wordCount _
  have hval : ValidDigits wordlistLen (encodeRadix wordlistLen wordCount (s * 256 + c)) :=
    encodeRadix_valid (by decide) wordCount _
  have hdec : decodeRadix wordlistLen (encodeRadix wordlistLen wordCount (s * 256 + c)) =
      s * 256 + c :=
    decodeRadix_encodeRadix (by decide) (packed_lt_capacity hs hc)
  have hdiv : (s * 256 + c) / 256 = s := by
    rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hc, Nat.add_zero]
  have hmod : (s * 256 + c) % 256 = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  unfold decodeWords
  rw [if_pos ⟨hlen, hval⟩, hdec, hdiv, hmod]
  constructor
  · intro h
    split at h
    · rename_i heq; exact heq.symm
    · exact Option.noConfusion h
  · intro heq
    rw [if_pos heq.symm]

theorem corrupted_word_checksum_rejected {checkFn : Nat → Nat}
    {s c' : Nat} (hs : s < secretSpace) (hc' : c' < 256) (hne : c' ≠ checkFn s) :
    decodeWords checkFn (encodeRadix wordlistLen wordCount (s * 256 + c')) = none := by
  have hlen : (encodeRadix wordlistLen wordCount (s * 256 + c')).length = wordCount :=
    encodeRadix_length wordlistLen wordCount _
  have hval : ValidDigits wordlistLen (encodeRadix wordlistLen wordCount (s * 256 + c')) :=
    encodeRadix_valid (by decide) wordCount _
  have hdec : decodeRadix wordlistLen (encodeRadix wordlistLen wordCount (s * 256 + c')) =
      s * 256 + c' :=
    decodeRadix_encodeRadix (by decide) (packed_lt_capacity hs hc')
  have hdiv : (s * 256 + c') / 256 = s := by
    rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hc', Nat.add_zero]
  have hmod : (s * 256 + c') % 256 = c' := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc']
  unfold decodeWords
  rw [if_pos ⟨hlen, hval⟩, hdec, hdiv, hmod, if_neg (Ne.symm hne)]

private theorem pow_le_of_bit_set {n k : Nat} (h : (n / 2 ^ k) % 2 ≠ 0) : 2 ^ k ≤ n :=
  match Nat.lt_or_ge n (2 ^ k) with
  | Or.inl hlt => absurd (by rw [Nat.div_eq_of_lt hlt]) h
  | Or.inr hge => hge

theorem flipBit_ne (n k : Nat) : flipBit n k ≠ n := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  unfold flipBit
  split
  · omega
  · rename_i h
    have hge : 2 ^ k ≤ n := pow_le_of_bit_set h
    omega

theorem flipBit_lt {n k w : Nat} (hn : n < 2 ^ w) (hk : k < w) :
    flipBit n k < 2 ^ w := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  unfold flipBit
  split
  · rename_i hbit
    have hsplit : 2 ^ w = 2 ^ (k + 1) * 2 ^ (w - (k + 1)) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.succ_le_of_lt hk)]
    have hdiv_lt : n / 2 ^ (k + 1) < 2 ^ (w - (k + 1)) := by
      rw [hsplit] at hn
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2
        (by rw [Nat.mul_comm]; exact hn)
    have hdiv2 : n / 2 ^ k = 2 * (n / 2 ^ (k + 1)) := by
      have h1 : n / 2 ^ (k + 1) = (n / 2 ^ k) / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      omega
    have hdm1 := Nat.div_add_mod n (2 ^ k)
    have hdm2 := Nat.div_add_mod n (2 ^ (k + 1))
    have hmod1 : n % 2 ^ k < 2 ^ k := Nat.mod_lt n hp
    have hrem : n % 2 ^ (k + 1) < 2 ^ k := by
      have hpow : 2 ^ (k + 1) * (n / 2 ^ (k + 1)) = 2 ^ k * (n / 2 ^ k) := by
        rw [hdiv2, Nat.pow_succ, Nat.mul_assoc]
      omega
    have hle : n / 2 ^ (k + 1) + 1 ≤ 2 ^ (w - (k + 1)) := Nat.succ_le_of_lt hdiv_lt
    have hmul := Nat.mul_le_mul_left (2 ^ (k + 1)) hle
    rw [Nat.mul_add, Nat.mul_one, ← hsplit] at hmul
    have hpow2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    omega
  · omega

theorem flipBit_checksum_byte {s c k : Nat} (hk : k < 8) :
    flipBit (s * 256 + c) k = s * 256 + flipBit c k := by
  have hpow : 256 = 2 ^ k * 2 ^ (8 - k) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hk)]
  have h2div : 2 ∣ 2 ^ (8 - k) := by
    cases h : 8 - k with
    | zero => omega
    | succ m => rw [Nat.pow_succ]; exact ⟨2 ^ m, Nat.mul_comm _ _⟩
  have hbit : ((s * 256 + c) / 2 ^ k) % 2 = (c / 2 ^ k) % 2 := by
    have h256 : s * 256 = 2 ^ k * (s * 2 ^ (8 - k)) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm s (2 ^ k), Nat.mul_assoc]
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
    rw [h256, Nat.mul_add_div hp]
    rcases h2div with ⟨m, hm⟩
    rw [hm, show s * (2 * m) = 2 * (s * m) by rw [← Nat.mul_assoc, Nat.mul_comm s 2, Nat.mul_assoc],
      Nat.mul_add_mod]
  unfold flipBit
  rw [hbit]
  split
  · omega
  · rename_i hne
    have hge : 2 ^ k ≤ c := pow_le_of_bit_set hne
    omega

theorem single_bit_checksum_flip_rejected {checkFn : Nat → Nat} (hchk : ∀ x, checkFn x < 256)
    {s k : Nat} (hs : s < secretSpace) (hk : k < 8) :
    decodeWords checkFn (encodeRadix wordlistLen wordCount (flipBit (s * 256 + checkFn s) k)) = none := by
  rw [flipBit_checksum_byte hk]
  exact corrupted_word_checksum_rejected hs
    (flipBit_lt (hchk s) hk)
    (flipBit_ne (checkFn s) k)

theorem flipBit_payload_bit {s c k : Nat} (hc : c < 256) :
    flipBit (s * 256 + c) (k + 8) = flipBit s k * 256 + c := by
  have hpow : 2 ^ (k + 8) = 256 * 2 ^ k := by
    rw [Nat.pow_add, show (2 : Nat) ^ 8 = 256 by decide, Nat.mul_comm]
  have hdiv : (s * 256 + c) / 2 ^ (k + 8) = s / 2 ^ k := by
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm s 256,
      Nat.mul_add_div (by decide), Nat.div_eq_of_lt hc, Nat.add_zero]
  unfold flipBit
  rw [hdiv]
  split
  · rw [Nat.add_mul, hpow, Nat.mul_comm 256 (2 ^ k)]
    omega
  · rename_i hne
    have hge : 2 ^ k ≤ s := pow_le_of_bit_set hne
    rw [Nat.sub_mul, hpow, Nat.mul_comm 256 (2 ^ k)]
    have hge2 : 2 ^ k * 256 ≤ s * 256 := Nat.mul_le_mul_right 256 hge
    omega

theorem single_bit_payload_flip_rejected_of_check_ne {checkFn : Nat → Nat}
    (hchk : ∀ x, checkFn x < 256) {s k : Nat} (hs : s < secretSpace) (hk : k < secretBytes * 8)
    (hdiff : checkFn (flipBit s k) ≠ checkFn s) :
    decodeWords checkFn
      (encodeRadix wordlistLen wordCount (flipBit (s * 256 + checkFn s) (k + 8))) = none := by
  rw [flipBit_payload_bit (hchk s)]
  exact corrupted_word_checksum_rejected (flipBit_lt hs hk) (hchk s) (Ne.symm hdiff)

theorem single_bit_any_flip_never_recovers_original {checkFn : Nat → Nat}
    (hchk : ∀ x, checkFn x < 256) {s k : Nat} (hs : s < secretSpace)
    (hk : k < wordCount * wordBits) :
    decodeWords checkFn (encodeRadix wordlistLen wordCount (flipBit (s * 256 + checkFn s) k)) ≠ some s := by
  intro heq
  have h1 := (decodeWords_iff hchk _ s).1 heq
  have hcap : 2 ^ (wordCount * wordBits) = wordlistLen ^ wordCount := by decide +kernel
  have hlt1 : flipBit (s * 256 + checkFn s) k < wordlistLen ^ wordCount := by
    rw [← hcap]
    exact flipBit_lt (hcap.symm ▸ packed_lt_capacity hs (hchk s)) hk
  have hlt2 : s * 256 + checkFn s < wordlistLen ^ wordCount := packed_lt_capacity hs (hchk s)
  have hnum := encodeRadix_injective (by decide) hlt1 hlt2 h1.2
  exact flipBit_ne (s * 256 + checkFn s) k hnum

-- Digit-view (21 groups = 84 digits) encoding and decoding theorems.
theorem encodeDigits_length (checkGroupFn : List Nat → Nat) (s : Nat) :
    (encodeDigits checkGroupFn s).length = totalDigits := by
  simp [encodeDigits, encodeRadix_length, secretDigits, digitGroupSize, totalDigits]

theorem encodeDigits_valid {checkGroupFn : List Nat → Nat} (s : Nat) :
    ValidDigits 10 (encodeDigits checkGroupFn s) := by
  intro d hmem
  simp only [encodeDigits, List.mem_append] at hmem
  rcases hmem with h1 | h2
  · exact encodeRadix_valid (by decide) secretDigits s d h1
  · exact encodeRadix_valid (by decide) digitGroupSize _ d h2

theorem decodeDigits_encodeDigits {checkGroupFn : List Nat → Nat}
    (hchk : ∀ bs, checkGroupFn bs < digitCheckModulus)
    {s : Nat} (hs : s < secretSpace) :
    decodeDigits checkGroupFn (encodeDigits checkGroupFn s) = some s := by
  have hlen : (encodeDigits checkGroupFn s).length = totalDigits := encodeDigits_length checkGroupFn s
  have hval : ValidDigits 10 (encodeDigits checkGroupFn s) := encodeDigits_valid s
  have hblen : (encodeRadix 10 secretDigits s).length = secretDigits :=
    encodeRadix_length 10 secretDigits s
  have htake : (encodeDigits checkGroupFn s).take secretDigits = encodeRadix 10 secretDigits s := by
    simp [encodeDigits, hblen]
  have hdrop : (encodeDigits checkGroupFn s).drop secretDigits =
      encodeRadix 10 digitGroupSize (checkGroupFn (encodeRadix 10 secretDigits s)) := by
    simp [encodeDigits, hblen]
  have hmod : digitCheckModulus = 10 ^ digitGroupSize := by decide
  have hdec_chk : decodeRadix 10 (encodeRadix 10 digitGroupSize (checkGroupFn (encodeRadix 10 secretDigits s))) =
      checkGroupFn (encodeRadix 10 secretDigits s) :=
    decodeRadix_encodeRadix (by decide) (hmod ▸ hchk _)
  have hs_lt_dec : s < 10 ^ secretDigits := Nat.lt_trans hs digit_capacity_minimal.2
  have hdec_s : decodeRadix 10 (encodeRadix 10 secretDigits s) = s :=
    decodeRadix_encodeRadix (by decide) hs_lt_dec
  unfold decodeDigits
  rw [if_pos ⟨hlen, hval⟩, htake, hdrop, hdec_chk, if_pos rfl, hdec_s, if_pos hs]

theorem decodeDigits_iff {checkGroupFn : List Nat → Nat}
    (hchk : ∀ bs, checkGroupFn bs < digitCheckModulus)
    (ds : List Nat) (s : Nat) :
    decodeDigits checkGroupFn ds = some s ↔ s < secretSpace ∧ ds = encodeDigits checkGroupFn s := by
  constructor
  · intro h
    unfold decodeDigits at h
    split at h
    · rename_i hok
      rcases hok with ⟨hlen, hval⟩
      split at h
      · rename_i hmatch
        split at h
        · rename_i hlt
          have hs_eq : decodeRadix 10 (ds.take secretDigits) = s := Option.some.inj h
          have hs_lt : s < secretSpace := hs_eq ▸ hlt
          have htake_len : (ds.take secretDigits).length = secretDigits := by
            rw [List.length_take, hlen]; decide
          have hdrop_len : (ds.drop secretDigits).length = digitGroupSize := by
            rw [List.length_drop, hlen]; decide
          have htake_val : ValidDigits 10 (ds.take secretDigits) :=
            fun d hd => hval d (List.mem_of_mem_take hd)
          have hdrop_val : ValidDigits 10 (ds.drop secretDigits) :=
            fun d hd => hval d (List.mem_of_mem_drop hd)
          have hbody : ds.take secretDigits = encodeRadix 10 secretDigits s := by
            have hre := encodeRadix_decodeRadix (by decide) htake_val
            rw [htake_len, hs_eq] at hre
            exact hre.symm
          have hchk_eq : ds.drop secretDigits =
              encodeRadix 10 digitGroupSize (checkGroupFn (ds.take secretDigits)) := by
            have hre := encodeRadix_decodeRadix (by decide) hdrop_val
            rw [hdrop_len, hmatch] at hre
            exact hre.symm
          have hds : ds = encodeDigits checkGroupFn s := by
            rw [← List.take_append_drop secretDigits ds, hchk_eq, hbody]
            rfl
          exact ⟨hs_lt, hds⟩
        · exact Option.noConfusion h
      · exact Option.noConfusion h
    · exact Option.noConfusion h
  · intro ⟨hs, hds⟩
    rw [hds]
    exact decodeDigits_encodeDigits hchk hs

theorem digits_out_of_range_rejected {checkGroupFn : List Nat → Nat}
    {n c : Nat} (hge : secretSpace ≤ n) (hlt : n < 10 ^ secretDigits) :
    decodeDigits checkGroupFn (encodeRadix 10 secretDigits n ++ encodeRadix 10 digitGroupSize c) = none := by
  have hblen : (encodeRadix 10 secretDigits n).length = secretDigits :=
    encodeRadix_length 10 secretDigits n
  have hdec : decodeRadix 10 (encodeRadix 10 secretDigits n) = n :=
    decodeRadix_encodeRadix (by decide) hlt
  unfold decodeDigits
  split
  · split
    · have htake : (encodeRadix 10 secretDigits n ++ encodeRadix 10 digitGroupSize c).take secretDigits =
          encodeRadix 10 secretDigits n := by
        simp [hblen]
      rw [htake, hdec, if_neg (Nat.not_lt.2 hge)]
    · rfl
  · rfl

theorem corrupted_digit_checksum_rejected {checkGroupFn : List Nat → Nat}
    {s c' : Nat} (hc' : c' < digitCheckModulus)
    (hne : c' ≠ checkGroupFn (encodeRadix 10 secretDigits s)) :
    decodeDigits checkGroupFn (encodeRadix 10 secretDigits s ++ encodeRadix 10 digitGroupSize c') = none := by
  have hblen : (encodeRadix 10 secretDigits s).length = secretDigits :=
    encodeRadix_length 10 secretDigits s
  have hmod : digitCheckModulus = 10 ^ digitGroupSize := by decide
  have hdec_c : decodeRadix 10 (encodeRadix 10 digitGroupSize c') = c' :=
    decodeRadix_encodeRadix (by decide) (hmod ▸ hc')
  unfold decodeDigits
  split
  · have htake : (encodeRadix 10 secretDigits s ++ encodeRadix 10 digitGroupSize c').take secretDigits =
        encodeRadix 10 secretDigits s := by
      simp [hblen]
    have hdrop : (encodeRadix 10 secretDigits s ++ encodeRadix 10 digitGroupSize c').drop secretDigits =
        encodeRadix 10 digitGroupSize c' := by
      simp [hblen]
    rw [htake, hdrop, hdec_c, if_neg hne]
  · rfl

theorem words_digits_same_secret {checkFn : Nat → Nat} {checkGroupFn : List Nat → Nat}
    (hw : ∀ x, checkFn x < 256) (hd : ∀ bs, checkGroupFn bs < digitCheckModulus)
    {s : Nat} (hs : s < secretSpace) :
    decodeWords checkFn (encodeWords checkFn s) = decodeDigits checkGroupFn (encodeDigits checkGroupFn s) := by
  rw [decodeWords_encodeWords hw hs, decodeDigits_encodeDigits hd hs]

theorem legacy_digit_counts_rejected :
    fromDigitCount legacyStandardDigits = none ∧
    fromDigitCount legacyLongDigits = none ∧
    ∀ n, fromDigitCount n = some () ↔ n = totalDigits := by
  refine ⟨by decide, by decide, ?_⟩
  intro n
  unfold fromDigitCount
  split <;> simp_all

theorem entropy_width_comparison :
    2 ^ 146 < 10 ^ legacyStandardSecretDigits ∧
    10 ^ legacyStandardSecretDigits < 2 ^ 147 ∧
    2 ^ 292 < 10 ^ legacyLongSecretDigits ∧
    10 ^ legacyLongSecretDigits < 2 ^ 293 ∧
    wordlistLen ^ wordCount / 256 = 2 ^ 256 := by
  decide +kernel

theorem walletSeed_disjoint_phantomKey (seedCheck keyCheck : Nat → Nat) (ws : List Nat) :
    ¬ (decodeWords keyCheck ws ≠ none ∧ acceptSeed seedCheck keyCheck ws ≠ none) := by
  rintro ⟨hkey, hseed⟩
  unfold acceptSeed at hseed
  cases h : decodeWords seedCheck ws with
  | none => simp [h] at hseed
  | some s =>
    simp only [h] at hseed
    by_cases hk : decodeWords keyCheck ws = none
    · exact hkey hk
    · rw [if_neg hk] at hseed
      exact hseed rfl

end Ghost.ClientCrypto

#print axioms Ghost.ClientCrypto.word_bit_width
#print axioms Ghost.ClientCrypto.word_radix_capacity
#print axioms Ghost.ClientCrypto.digit_capacity_minimal
#print axioms Ghost.ClientCrypto.encodeWords_length
#print axioms Ghost.ClientCrypto.encodeWords_valid
#print axioms Ghost.ClientCrypto.decodeWords_encodeWords
#print axioms Ghost.ClientCrypto.encodeWords_injective
#print axioms Ghost.ClientCrypto.decodeWords_iff
#print axioms Ghost.ClientCrypto.word_checksum_unique
#print axioms Ghost.ClientCrypto.corrupted_word_checksum_rejected
#print axioms Ghost.ClientCrypto.flipBit_ne
#print axioms Ghost.ClientCrypto.flipBit_lt
#print axioms Ghost.ClientCrypto.flipBit_checksum_byte
#print axioms Ghost.ClientCrypto.single_bit_checksum_flip_rejected
#print axioms Ghost.ClientCrypto.flipBit_payload_bit
#print axioms Ghost.ClientCrypto.single_bit_payload_flip_rejected_of_check_ne
#print axioms Ghost.ClientCrypto.single_bit_any_flip_never_recovers_original
#print axioms Ghost.ClientCrypto.encodeDigits_length
#print axioms Ghost.ClientCrypto.encodeDigits_valid
#print axioms Ghost.ClientCrypto.decodeDigits_encodeDigits
#print axioms Ghost.ClientCrypto.decodeDigits_iff
#print axioms Ghost.ClientCrypto.digits_out_of_range_rejected
#print axioms Ghost.ClientCrypto.corrupted_digit_checksum_rejected
#print axioms Ghost.ClientCrypto.words_digits_same_secret
#print axioms Ghost.ClientCrypto.legacy_digit_counts_rejected
#print axioms Ghost.ClientCrypto.entropy_width_comparison
#print axioms Ghost.ClientCrypto.walletSeed_disjoint_phantomKey
