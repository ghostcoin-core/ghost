import Std
import ClientCryptoLayout

namespace Ghost.ClientCrypto

-- Fixed-width big-endian positional encoding, shared across domain preimages,
-- Phantom Key word/digit views, and note field layouts.
def encodeRadix (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | w + 1, n => encodeRadix base w (n / base) ++ [n % base]

def decodeRadix (base : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d * base ^ ds.length + decodeRadix base ds

def ValidDigits (base : Nat) (xs : List Nat) : Prop :=
  ∀ d ∈ xs, d < base

instance (base : Nat) (xs : List Nat) : Decidable (ValidDigits base xs) := by
  unfold ValidDigits
  infer_instance

abbrev ValidBytes (xs : List Nat) : Prop := ValidDigits 256 xs
abbrev encodeBE (w n : Nat) : List Nat := encodeRadix 256 w n
abbrev decodeBE (bs : List Nat) : Nat := decodeRadix 256 bs

theorem encodeRadix_length (base w n : Nat) : (encodeRadix base w n).length = w := by
  induction w generalizing n <;> simp_all [encodeRadix]

theorem encodeRadix_valid {base : Nat} (pos : 0 < base) (w n : Nat) :
    ValidDigits base (encodeRadix base w n) := by
  induction w generalizing n with
  | zero => simp [encodeRadix, ValidDigits]
  | succ w ih =>
    intro d hmem
    simp only [encodeRadix, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hhead | hlast
    · exact ih _ d hhead
    · rw [hlast]; exact Nat.mod_lt _ pos

theorem decodeRadix_append (base : Nat) (xs ys : List Nat) :
    decodeRadix base (xs ++ ys) = decodeRadix base xs * base ^ ys.length + decodeRadix base ys := by
  induction xs with
  | nil => simp [decodeRadix]
  | cons d ds ih =>
    simp only [List.cons_append, decodeRadix, List.length_append, ih, Nat.pow_add]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem decodeRadix_lt {base : Nat} {xs : List Nat} (ok : ValidDigits base xs) :
    decodeRadix base xs < base ^ xs.length := by
  induction xs with
  | nil => simp [decodeRadix]
  | cons d ds ih =>
    have hd : d < base := ok d (by simp)
    have hrest : decodeRadix base ds < base ^ ds.length :=
      ih (fun x hx => ok x (by simp [hx]))
    have hstep := Nat.mul_le_mul_right (base ^ ds.length) (Nat.succ_le_of_lt hd)
    rw [Nat.succ_mul] at hstep
    rw [List.length_cons, Nat.pow_succ', decodeRadix]
    omega

theorem decodeRadix_encodeRadix {base w n : Nat} (pos : 0 < base) (fits : n < base ^ w) :
    decodeRadix base (encodeRadix base w n) = n := by
  induction w generalizing n with
  | zero =>
    rw [Nat.pow_zero] at fits
    simp [decodeRadix, encodeRadix, show n = 0 by omega]
  | succ w ih =>
    rw [Nat.pow_succ] at fits
    have hdiv : n / base < base ^ w := (Nat.div_lt_iff_lt_mul pos).2 fits
    rw [encodeRadix, decodeRadix_append, ih hdiv]
    simp only [List.length_singleton, Nat.pow_one, decodeRadix, List.length_nil, Nat.pow_zero,
      Nat.mul_one, Nat.add_zero]
    exact Nat.div_add_mod' n base

private theorem encodeRadix_cons {base w d n : Nat} (pos : 0 < base)
    (hd : d < base) (hn : n < base ^ w) :
    encodeRadix base (w + 1) (d * base ^ w + n) = d :: encodeRadix base w n := by
  induction w generalizing n with
  | zero =>
    rw [Nat.pow_zero] at hn
    have h0 : n = 0 := by omega
    subst h0
    simp only [encodeRadix, Nat.pow_zero, Nat.mul_one, Nat.add_zero, List.nil_append,
      Nat.mod_eq_of_lt hd]
  | succ w ih =>
    rw [Nat.pow_succ] at hn
    have hdiv_n : n / base < base ^ w := (Nat.div_lt_iff_lt_mul pos).2 hn
    have hdiv : (d * base ^ (w + 1) + n) / base = d * base ^ w + n / base := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (d * base ^ w) base, Nat.mul_add_div pos]
    have hmod : (d * base ^ (w + 1) + n) % base = n % base := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (d * base ^ w) base, Nat.mul_add_mod]
    rw [encodeRadix, hdiv, hmod, ih hdiv_n, encodeRadix, List.cons_append]

theorem encodeRadix_decodeRadix {base : Nat} {xs : List Nat} (pos : 0 < base)
    (ok : ValidDigits base xs) :
    encodeRadix base xs.length (decodeRadix base xs) = xs := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    have hd : d < base := ok d (by simp)
    have hds : ValidDigits base ds := fun x hx => ok x (by simp [hx])
    rw [List.length_cons, decodeRadix, encodeRadix_cons pos hd (decodeRadix_lt hds), ih hds]

theorem encodeRadix_injective {base w a b : Nat} (pos : 0 < base)
    (ha : a < base ^ w) (hb : b < base ^ w)
    (heq : encodeRadix base w a = encodeRadix base w b) : a = b := by
  have h := congrArg (decodeRadix base) heq
  rwa [decodeRadix_encodeRadix pos ha, decodeRadix_encodeRadix pos hb] at h

theorem encodeBE_length (w n : Nat) : (encodeBE w n).length = w :=
  encodeRadix_length 256 w n

theorem encodeBE_valid (w n : Nat) : ValidBytes (encodeBE w n) :=
  encodeRadix_valid (by decide) w n

theorem encodeBE_injective {w a b : Nat} (ha : a < 256 ^ w) (hb : b < 256 ^ w)
    (heq : encodeBE w a = encodeBE w b) : a = b :=
  encodeRadix_injective (by decide) ha hb heq

-- Every domain separation role used across client/src/ and the three Guard/Policy
-- hash tags in proofs/src/hash.rs invoked by note.rs and guard.rs.
inductive DomainRole
  | keyCheck
  | secret
  | revealSecret
  | blinding
  | noteKey
  | dataKey
  | noteTag
  | noteLookup
  | walletAccount
  | walletSeedResample
  | guardSecret
  | coinCommitment
  | dataCommitment
  | contentFingerprint
  | coinFingerprintV2
  | dataFingerprintV2
  | coinMarkerV2
  | dataMarkerV2
  | emptyLeaf
  | coinLookupLeaf
  | coinLookupNode
  | dataLookupLeaf
  | dataLookupNode
  | coinMarkerSetLeaf
  | coinMarkerSetNode
  | dataMarkerSetNode
  | blockLookupDigest
  | policyParams
  | policyRegistry
  | revealPolicyV2
  | policyOverrideV1
  | policyActionV1
  | accountAddress
  | accountTx
  | headerMmrLeaf
  | headerMmrNode
  | headerMmrRoot
  | dataCommitReceipt
  | dataRevealReceipt
  | commitReceipt
  | revealReceipt
  | policyRevealReceipt
  | txContextRole
  | dataCopyRole
deriving DecidableEq, Repr

def allRoles : List DomainRole := [
  .keyCheck, .secret, .revealSecret, .blinding, .noteKey, .dataKey,
  .noteTag, .noteLookup, .walletAccount, .walletSeedResample, .guardSecret,
  .coinCommitment, .dataCommitment, .contentFingerprint,
  .coinFingerprintV2, .dataFingerprintV2, .coinMarkerV2, .dataMarkerV2,
  .emptyLeaf, .coinLookupLeaf, .coinLookupNode, .dataLookupLeaf, .dataLookupNode,
  .coinMarkerSetLeaf, .coinMarkerSetNode, .dataMarkerSetNode, .blockLookupDigest,
  .policyParams, .policyRegistry, .revealPolicyV2, .policyOverrideV1, .policyActionV1,
  .accountAddress, .accountTx, .headerMmrLeaf, .headerMmrNode, .headerMmrRoot,
  .dataCommitReceipt, .dataRevealReceipt, .commitReceipt, .revealReceipt,
  .policyRevealReceipt, .txContextRole, .dataCopyRole
]

def tagBytes : DomainRole → List Nat
  | .keyCheck => tagKeyCheck
  | .secret => tagSecret
  | .revealSecret => tagRevealSecret
  | .blinding => tagBlinding
  | .noteKey => tagNoteKey
  | .dataKey => tagDataKey
  | .noteTag => tagNoteTag
  | .noteLookup => tagNoteLookup
  | .walletAccount => tagWalletAccount
  | .walletSeedResample => tagWalletSeedResample
  | .guardSecret => tagGuardSecret
  | .coinCommitment => tagCoinCommitment
  | .dataCommitment => tagDataCommitment
  | .contentFingerprint => tagContentFingerprint
  | .coinFingerprintV2 => tagCoinFingerprintV2
  | .dataFingerprintV2 => tagDataFingerprintV2
  | .coinMarkerV2 => tagCoinMarkerV2
  | .dataMarkerV2 => tagDataMarkerV2
  | .emptyLeaf => tagEmptyLeaf
  | .coinLookupLeaf => tagCoinLookupLeaf
  | .coinLookupNode => tagCoinLookupNode
  | .dataLookupLeaf => tagDataLookupLeaf
  | .dataLookupNode => tagDataLookupNode
  | .coinMarkerSetLeaf => tagCoinMarkerSetLeaf
  | .coinMarkerSetNode => tagCoinMarkerSetNode
  | .dataMarkerSetNode => tagDataMarkerSetNode
  | .blockLookupDigest => tagBlockLookupDigest
  | .policyParams => tagPolicyParams
  | .policyRegistry => tagPolicyRegistry
  | .revealPolicyV2 => tagRevealPolicyV2
  | .policyOverrideV1 => tagPolicyOverrideV1
  | .policyActionV1 => tagPolicyActionV1
  | .accountAddress => tagAccountAddress
  | .accountTx => tagAccountTx
  | .headerMmrLeaf => tagHeaderMmrLeaf
  | .headerMmrNode => tagHeaderMmrNode
  | .headerMmrRoot => tagHeaderMmrRoot
  | .dataCommitReceipt => tagDataCommitReceipt
  | .dataRevealReceipt => tagDataRevealReceipt
  | .commitReceipt => tagCommitReceipt
  | .revealReceipt => tagRevealReceipt
  | .policyRevealReceipt => tagPolicyRevealReceipt
  | .txContextRole => txContext
  | .dataCopyRole => dataCopyDomain

-- Models `hash::tagged`: one tag-length byte, then the tag's ASCII bytes, then payload.
def taggedInput (tag payload : List Nat) : List Nat :=
  tag.length :: (tag ++ payload)

def isPrefixBool : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => decide (x = y) && isPrefixBool xs ys

theorem isPrefixBool_iff (xs ys : List Nat) :
    isPrefixBool xs ys = true ↔ List.IsPrefix xs ys := by
  induction xs generalizing ys with
  | nil => simp [isPrefixBool]
  | cons x xs ih =>
    cases ys with
    | nil => simp [isPrefixBool]
    | cons y ys =>
      simp only [isPrefixBool, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨rfl, ⟨t, ht⟩⟩
        exact ⟨t, by simp [ht]⟩
      · rintro ⟨t, ht⟩
        simp only [List.cons_append, List.cons.injEq] at ht
        exact ⟨ht.1, ⟨t, ht.2⟩⟩

theorem allRoles_complete (r : DomainRole) : r ∈ allRoles := by
  cases r <;> decide

private def tagValidBool (r : DomainRole) : Bool :=
  let t := tagBytes r
  decide (0 < t.length ∧ t.length < 256) && t.all (fun b => decide (32 ≤ b ∧ b < 127))

private def allTagsValid : Bool :=
  allRoles.all tagValidBool

private def allTagsDistinct : Bool :=
  allRoles.all (fun r₁ => allRoles.all (fun r₂ => decide (r₁ = r₂) || decide (tagBytes r₁ ≠ tagBytes r₂)))

private def allTagsPrefixFree : Bool :=
  allRoles.all (fun r₁ => allRoles.all (fun r₂ => decide (r₁ = r₂) || !isPrefixBool (tagBytes r₁) (tagBytes r₂)))

private theorem allTagsValid_true : allTagsValid = true := by decide +kernel
private theorem allTagsDistinct_true : allTagsDistinct = true := by decide +kernel
private theorem allTagsPrefixFree_true : allTagsPrefixFree = true := by decide +kernel

theorem tagBytes_valid (r : DomainRole) :
    0 < (tagBytes r).length ∧ (tagBytes r).length < 256 ∧
      ∀ b ∈ tagBytes r, 32 ≤ b ∧ b < 127 := by
  have h := List.all_eq_true.mp allTagsValid_true r (allRoles_complete r)
  simp only [tagValidBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem tagBytes_injective {r₁ r₂ : DomainRole} (heq : tagBytes r₁ = tagBytes r₂) :
    r₁ = r₂ := by
  have h1 := List.all_eq_true.mp allTagsDistinct_true r₁ (allRoles_complete r₁)
  have h2 := List.all_eq_true.mp h1 r₂ (allRoles_complete r₂)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with hsame | hne
  · exact hsame
  · exact absurd heq hne

theorem tagBytes_prefix_free {r₁ r₂ : DomainRole}
    (hp : List.IsPrefix (tagBytes r₁) (tagBytes r₂)) : r₁ = r₂ := by
  have h1 := List.all_eq_true.mp allTagsPrefixFree_true r₁ (allRoles_complete r₁)
  have h2 := List.all_eq_true.mp h1 r₂ (allRoles_complete r₂)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h2
  rcases h2 with hsame | hnotp
  · exact hsame
  · have ht := (isPrefixBool_iff (tagBytes r₁) (tagBytes r₂)).2 hp
    rw [hnotp] at ht
    contradiction

-- Unambiguous framing: length-prefixed tags uniquely determine both tag and payload.
theorem taggedInput_injective (t₁ t₂ p₁ p₂ : List Nat) :
    taggedInput t₁ p₁ = taggedInput t₂ p₂ ↔ t₁ = t₂ ∧ p₁ = p₂ := by
  constructor
  · intro h
    simp only [taggedInput, List.cons.injEq] at h
    exact List.append_inj h.2 h.1
  · rintro ⟨rfl, rfl⟩
    rfl

theorem distinct_roles_disjoint_preimage {r₁ r₂ : DomainRole} (p₁ p₂ : List Nat)
    (hne : r₁ ≠ r₂) :
    taggedInput (tagBytes r₁) p₁ ≠ taggedInput (tagBytes r₂) p₂ := by
  intro h
  have htag := ((taggedInput_injective _ _ _ _).1 h).1
  exact hne (tagBytes_injective htag)

-- Key derivation preimages (`client/src/derive.rs`).
inductive KeyDeriveRole
  | secret
  | revealSecret
  | blinding (index : Nat)
  | noteKey
  | dataKey
deriving DecidableEq, Repr

def KeyDeriveRole.valid : KeyDeriveRole → Prop
  | .blinding i => i < 2 ^ 64
  | _ => True

def KeyDeriveRole.domainRole : KeyDeriveRole → DomainRole
  | .secret => .secret
  | .revealSecret => .revealSecret
  | .blinding _ => .blinding
  | .noteKey => .noteKey
  | .dataKey => .dataKey

def KeyDeriveRole.payload (kb : List Nat) : KeyDeriveRole → List Nat
  | .secret => kb
  | .revealSecret => kb
  | .blinding i => kb ++ encodeBE 8 i
  | .noteKey => kb
  | .dataKey => kb

def keyDerivePreimage (kb : List Nat) (d : KeyDeriveRole) : List Nat :=
  taggedInput (tagBytes d.domainRole) (d.payload kb)

theorem keyDerive_injective {kb₁ kb₂ : List Nat} {d₁ d₂ : KeyDeriveRole}
    (hk₁ : kb₁.length = keyBytesLen) (hk₂ : kb₂.length = keyBytesLen)
    (hd₁ : d₁.valid) (hd₂ : d₂.valid)
    (heq : keyDerivePreimage kb₁ d₁ = keyDerivePreimage kb₂ d₂) :
    kb₁ = kb₂ ∧ d₁ = d₂ := by
  have ⟨htag, hpay⟩ := (taggedInput_injective _ _ _ _).1 heq
  have hrole : d₁.domainRole = d₂.domainRole := tagBytes_injective htag
  cases d₁ <;> cases d₂ <;> simp [KeyDeriveRole.domainRole, KeyDeriveRole.payload] at hrole hpay
  · exact ⟨hpay, rfl⟩
  · exact ⟨hpay, rfl⟩
  · rename_i i₁ i₂
    have ⟨hkb, hidx⟩ := List.append_inj hpay (hk₁.trans hk₂.symm)
    have hpow : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
    exact ⟨hkb, congrArg KeyDeriveRole.blinding (encodeBE_injective (hpow.symm ▸ hd₁) (hpow.symm ▸ hd₂) hidx)⟩
  · exact ⟨hpay, rfl⟩
  · exact ⟨hpay, rfl⟩

theorem blinding_distinct_indices {kb : List Nat} {i j : Nat}
    (hkb : kb.length = keyBytesLen) (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (hne : i ≠ j) :
    keyDerivePreimage kb (.blinding i) ≠ keyDerivePreimage kb (.blinding j) := by
  intro heq
  have h := (keyDerive_injective (d₁ := .blinding i) (d₂ := .blinding j) hkb hkb hi hj heq).2
  cases h
  exact hne rfl

-- Words check vs digits check under `TAG_KEY_CHECK`: disjoint payload widths (34 vs 82).
def keyCheckWordsPreimage (secret : List Nat) : List Nat :=
  taggedInput tagKeyCheck (keyFormatCode :: keyCheckVersion :: secret)

def keyCheckDigitsPreimage (digits : List Nat) : List Nat :=
  taggedInput tagKeyCheck (keyFormatCode :: keyCheckVersion :: digits)

theorem keyCheck_words_disjoint_digits {secret digits : List Nat}
    (hs : secret.length = secretBytes) (hd : digits.length = secretDigits) :
    keyCheckWordsPreimage secret ≠ keyCheckDigitsPreimage digits := by
  intro heq
  have hlen := congrArg List.length heq
  simp [keyCheckWordsPreimage, keyCheckDigitsPreimage, taggedInput, hs, hd,
    secretBytes, secretDigits] at hlen

-- 3-byte nonce prefix tag (`note_tag.rs`) vs 16-byte lookup tag (`lookup.rs`).
def noteTagPreimage (kn : List Nat) (i : Nat) : List Nat :=
  taggedInput tagNoteTag (kn ++ encodeBE 8 i)

def noteLookupPreimage (kn : List Nat) (i : Nat) : List Nat :=
  taggedInput tagNoteLookup (kn ++ encodeBE 8 i)

theorem noteTag_disjoint_noteLookup (kn₁ kn₂ : List Nat) (i₁ i₂ : Nat) :
    noteTagPreimage kn₁ i₁ ≠ noteLookupPreimage kn₂ i₂ :=
  distinct_roles_disjoint_preimage (r₁ := .noteTag) (r₂ := .noteLookup) _ _ (by decide)

theorem noteTag_injective {kn₁ kn₂ : List Nat} {i₁ i₂ : Nat}
    (hkn₁ : kn₁.length = 32) (hkn₂ : kn₂.length = 32)
    (hi₁ : i₁ < 2 ^ 64) (hi₂ : i₂ < 2 ^ 64) :
    noteTagPreimage kn₁ i₁ = noteTagPreimage kn₂ i₂ ↔ kn₁ = kn₂ ∧ i₁ = i₂ := by
  constructor
  · intro heq
    have hpay := ((taggedInput_injective _ _ _ _).1 heq).2
    have ⟨hkn, hidx⟩ := List.append_inj hpay (hkn₁.trans hkn₂.symm)
    have hpow : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
    exact ⟨hkn, encodeBE_injective (hpow.symm ▸ hi₁) (hpow.symm ▸ hi₂) hidx⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem noteLookup_injective {kn₁ kn₂ : List Nat} {i₁ i₂ : Nat}
    (hkn₁ : kn₁.length = 32) (hkn₂ : kn₂.length = 32)
    (hi₁ : i₁ < 2 ^ 64) (hi₂ : i₂ < 2 ^ 64) :
    noteLookupPreimage kn₁ i₁ = noteLookupPreimage kn₂ i₂ ↔ kn₁ = kn₂ ∧ i₁ = i₂ := by
  constructor
  · intro heq
    have hpay := ((taggedInput_injective _ _ _ _).1 heq).2
    have ⟨hkn, hidx⟩ := List.append_inj hpay (hkn₁.trans hkn₂.symm)
    have hpow : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
    exact ⟨hkn, encodeBE_injective (hpow.symm ▸ hi₁) (hpow.symm ▸ hi₂) hidx⟩
  · rintro ⟨rfl, rfl⟩
    rfl

-- Commitment fingerprints, commitments, and markers (`client/src/commit.rs`).
def coinFingerprintPreimage (s r b salt rule : List Nat) : List Nat :=
  taggedInput tagCoinFingerprintV2 (s ++ r ++ b ++ salt ++ coinV2Bytes ++ List.replicate 32 0 ++ rule)

def dataFingerprintPreimage (s r b salt cf rule : List Nat) : List Nat :=
  taggedInput tagDataFingerprintV2 (s ++ r ++ b ++ salt ++ dataV2Bytes ++ cf ++ rule)

def coinCommitmentPreimage (fp v : List Nat) : List Nat :=
  taggedInput tagCoinCommitment (coinV2Bytes ++ fp ++ v)

def dataCommitmentPreimage (fp : List Nat) : List Nat :=
  taggedInput tagDataCommitment (dataV2Bytes ++ encodeBE 32 dataReserveWei ++ fp)

def coinMarkerPreimage (r b salt : List Nat) : List Nat :=
  taggedInput tagCoinMarkerV2 (r ++ b ++ salt)

def dataMarkerPreimage (r b salt : List Nat) : List Nat :=
  taggedInput tagDataMarkerV2 (r ++ b ++ salt)

theorem coinFingerprint_disjoint_dataFingerprint (s₁ r₁ b₁ salt₁ rule₁ s₂ r₂ b₂ salt₂ cf₂ rule₂ : List Nat) :
    coinFingerprintPreimage s₁ r₁ b₁ salt₁ rule₁ ≠ dataFingerprintPreimage s₂ r₂ b₂ salt₂ cf₂ rule₂ :=
  distinct_roles_disjoint_preimage (r₁ := .coinFingerprintV2) (r₂ := .dataFingerprintV2) _ _ (by decide)

theorem coinCommitment_disjoint_dataCommitment (fp₁ v₁ fp₂ : List Nat) :
    coinCommitmentPreimage fp₁ v₁ ≠ dataCommitmentPreimage fp₂ :=
  distinct_roles_disjoint_preimage (r₁ := .coinCommitment) (r₂ := .dataCommitment) _ _ (by decide)

theorem coinMarker_disjoint_dataMarker (r₁ b₁ salt₁ r₂ b₂ salt₂ : List Nat) :
    coinMarkerPreimage r₁ b₁ salt₁ ≠ dataMarkerPreimage r₂ b₂ salt₂ :=
  distinct_roles_disjoint_preimage (r₁ := .coinMarkerV2) (r₂ := .dataMarkerV2) _ _ (by decide)

theorem coinFingerprint_injective {s₁ r₁ b₁ salt₁ rule₁ s₂ r₂ b₂ salt₂ rule₂ : List Nat}
    (hs₁ : s₁.length = 32) (hs₂ : s₂.length = 32)
    (hr₁ : r₁.length = 32) (hr₂ : r₂.length = 32)
    (hb₁ : b₁.length = 32) (hb₂ : b₂.length = 32)
    (hsa₁ : salt₁.length = saltBytes) (hsa₂ : salt₂.length = saltBytes)
    (heq : coinFingerprintPreimage s₁ r₁ b₁ salt₁ rule₁ = coinFingerprintPreimage s₂ r₂ b₂ salt₂ rule₂) :
    s₁ = s₂ ∧ r₁ = r₂ ∧ b₁ = b₂ ∧ salt₁ = salt₂ ∧ rule₁ = rule₂ := by
  have hpay := ((taggedInput_injective _ _ _ _).1 heq).2
  have ⟨hpre, hrule⟩ := List.append_inj hpay (by simp [hs₁, hs₂, hr₁, hr₂, hb₁, hb₂, hsa₁, hsa₂])
  have ⟨hpre2, _⟩ := List.append_inj hpre (by simp [hs₁, hs₂, hr₁, hr₂, hb₁, hb₂, hsa₁, hsa₂])
  have ⟨hpre3, _⟩ := List.append_inj hpre2 (by simp [hs₁, hs₂, hr₁, hr₂, hb₁, hb₂, hsa₁, hsa₂])
  have ⟨hsrb, hsalt⟩ := List.append_inj hpre3 (by simp [hs₁, hs₂, hr₁, hr₂, hb₁, hb₂])
  have ⟨hsr, hb⟩ := List.append_inj hsrb (by simp [hs₁, hs₂, hr₁, hr₂])
  have ⟨hs, hr⟩ := List.append_inj hsr (hs₁.trans hs₂.symm)
  exact ⟨hs, hr, hb, hsalt, hrule⟩

theorem dataFingerprint_injective {s₁ r₁ b₁ salt₁ cf₁ rule₁ s₂ r₂ b₂ salt₂ cf₂ rule₂ : List Nat}
    (hs₁ : s₁.length = 32) (hs₂ : s₂.length = 32)
    (hr₁ : r₁.length = 32) (hr₂ : r₂.length = 32)
    (hb₁ : b₁.length = 32) (hb₂ : b₂.length = 32)
    (hsa₁ : salt₁.length = saltBytes) (hsa₂ : salt₂.length = saltBytes)
    (hcf₁ : cf₁.length = 32) (hcf₂ : cf₂.length = 32)
    (heq : dataFingerprintPreimage s₁ r₁ b₁ salt₁ cf₁ rule₁ = dataFingerprintPreimage s₂ r₂ b₂ salt₂ cf₂ rule₂) :
    s₁ = s₂ ∧ r₁ = r₂ ∧ b₁ = b₂ ∧ salt₁ = salt₂ ∧ cf₁ = cf₂ ∧ rule₁ = rule₂ := by
  have hpay := ((taggedInput_injective _ _ _ _).1 heq).2
  have ⟨hpre, hrule⟩ := List.append_inj hpay (by simp [hs₁, hs₂, hr₁, hr₂, hb₁, hb₂, hsa₁, hsa₂, hcf₁, hcf₂])
  have ⟨hpre2, hcf⟩ := List.append_inj hpre (by simp [hs₁, hs₂, hr₁, hr₂, hb₁, hb₂, hsa₁, hsa₂])
  have ⟨hpre3, _⟩ := List.append_inj hpre2 (by simp [hs₁, hs₂, hr₁, hr₂, hb₁, hb₂, hsa₁, hsa₂])
  have ⟨hsrb, hsalt⟩ := List.append_inj hpre3 (by simp [hs₁, hs₂, hr₁, hr₂, hb₁, hb₂])
  have ⟨hsr, hb⟩ := List.append_inj hsrb (by simp [hs₁, hs₂, hr₁, hr₂])
  have ⟨hs, hr⟩ := List.append_inj hsr (hs₁.trans hs₂.symm)
  exact ⟨hs, hr, hb, hsalt, hcf, hrule⟩

theorem coinMarker_injective {r₁ b₁ salt₁ r₂ b₂ salt₂ : List Nat}
    (hr₁ : r₁.length = 32) (hr₂ : r₂.length = 32)
    (hb₁ : b₁.length = 32) (hb₂ : b₂.length = 32)
    (heq : coinMarkerPreimage r₁ b₁ salt₁ = coinMarkerPreimage r₂ b₂ salt₂) :
    r₁ = r₂ ∧ b₁ = b₂ ∧ salt₁ = salt₂ := by
  have hpay := ((taggedInput_injective _ _ _ _).1 heq).2
  have ⟨hrb, hsalt⟩ := List.append_inj hpay (by simp [hr₁, hr₂, hb₁, hb₂])
  have ⟨hr, hb⟩ := List.append_inj hrb (hr₁.trans hr₂.symm)
  exact ⟨hr, hb, hsalt⟩

theorem dataMarker_injective {r₁ b₁ salt₁ r₂ b₂ salt₂ : List Nat}
    (hr₁ : r₁.length = 32) (hr₂ : r₂.length = 32)
    (hb₁ : b₁.length = 32) (hb₂ : b₂.length = 32)
    (heq : dataMarkerPreimage r₁ b₁ salt₁ = dataMarkerPreimage r₂ b₂ salt₂) :
    r₁ = r₂ ∧ b₁ = b₂ ∧ salt₁ = salt₂ := by
  have hpay := ((taggedInput_injective _ _ _ _).1 heq).2
  have ⟨hrb, hsalt⟩ := List.append_inj hpay (by simp [hr₁, hr₂, hb₁, hb₂])
  have ⟨hr, hb⟩ := List.append_inj hrb (hr₁.trans hr₂.symm)
  exact ⟨hr, hb, hsalt⟩

-- Guard secrets, policy hashes, wallet account derivations, and account addresses.
def guardSecretPreimage (seed : List Nat) (idx : Nat) : List Nat :=
  taggedInput tagGuardSecret (seed ++ encodeBE 4 idx)

def walletAccountPreimage (seed : List Nat) (scheme idx : Nat) : List Nat :=
  taggedInput tagWalletAccount (seed ++ encodeBE 2 scheme ++ encodeBE 4 idx)

def walletSeedResamplePreimage (seed : List Nat) (ctr : Nat) : List Nat :=
  taggedInput tagWalletSeedResample (seed ++ encodeBE 4 ctr)

def policyOverridePreimage (secret : List Nat) : List Nat :=
  taggedInput tagPolicyOverrideV1 secret

def policyActionPreimage (stopRoot actionSalt : List Nat) : List Nat :=
  taggedInput tagPolicyActionV1 (stopRoot ++ actionSalt)

def accountScheme (scheme : Nat) : Nat :=
  if scheme = schemeRescue then schemeRescueKey else scheme

def accountAddressPreimage (scheme : Nat) (pk : List Nat) : List Nat :=
  taggedInput tagAccountAddress (encodeBE 2 (accountScheme scheme) ++ pk)

theorem guardSecret_injective {seed₁ seed₂ : List Nat} {i₁ i₂ : Nat}
    (hs₁ : seed₁.length = seedBytes) (hs₂ : seed₂.length = seedBytes)
    (hi₁ : i₁ < 2 ^ 32) (hi₂ : i₂ < 2 ^ 32) :
    guardSecretPreimage seed₁ i₁ = guardSecretPreimage seed₂ i₂ ↔ seed₁ = seed₂ ∧ i₁ = i₂ := by
  constructor
  · intro heq
    have hpay := ((taggedInput_injective _ _ _ _).1 heq).2
    have ⟨hs, hi⟩ := List.append_inj hpay (hs₁.trans hs₂.symm)
    have hpow : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
    exact ⟨hs, encodeBE_injective (hpow.symm ▸ hi₁) (hpow.symm ▸ hi₂) hi⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem walletAccount_injective {seed₁ seed₂ : List Nat} {sc₁ sc₂ i₁ i₂ : Nat}
    (hs₁ : seed₁.length = seedBytes) (hs₂ : seed₂.length = seedBytes)
    (hsc₁ : sc₁ < 2 ^ 16) (hsc₂ : sc₂ < 2 ^ 16)
    (hi₁ : i₁ < 2 ^ 32) (hi₂ : i₂ < 2 ^ 32) :
    walletAccountPreimage seed₁ sc₁ i₁ = walletAccountPreimage seed₂ sc₂ i₂ ↔
      seed₁ = seed₂ ∧ sc₁ = sc₂ ∧ i₁ = i₂ := by
  constructor
  · intro heq
    have hpay := ((taggedInput_injective _ _ _ _).1 heq).2
    have ⟨hss, hi⟩ := List.append_inj hpay (by simp [hs₁, hs₂, encodeBE_length])
    have ⟨hs, hsc⟩ := List.append_inj hss (hs₁.trans hs₂.symm)
    have hpow2 : (256 : Nat) ^ 2 = 2 ^ 16 := by decide
    have hpow4 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
    exact ⟨hs, encodeBE_injective (hpow2.symm ▸ hsc₁) (hpow2.symm ▸ hsc₂) hsc,
      encodeBE_injective (hpow4.symm ▸ hi₁) (hpow4.symm ▸ hi₂) hi⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem walletSeed_roles_disjoint (seed₁ seed₂ : List Nat) (scheme i₁ i₂ : Nat) :
    guardSecretPreimage seed₁ i₁ ≠ walletAccountPreimage seed₂ scheme i₂ ∧
    guardSecretPreimage seed₁ i₁ ≠ walletSeedResamplePreimage seed₂ i₂ ∧
    walletAccountPreimage seed₁ scheme i₁ ≠ walletSeedResamplePreimage seed₂ i₂ :=
  ⟨distinct_roles_disjoint_preimage (r₁ := .guardSecret) (r₂ := .walletAccount) _ _ (by decide),
   distinct_roles_disjoint_preimage (r₁ := .guardSecret) (r₂ := .walletSeedResample) _ _ (by decide),
   distinct_roles_disjoint_preimage (r₁ := .walletAccount) (r₂ := .walletSeedResample) _ _ (by decide)⟩

theorem plain_vs_rescue_account_seed_disjoint {seed₁ seed₂ : List Nat} {i₁ i₂ : Nat}
    (hs₁ : seed₁.length = seedBytes) (hs₂ : seed₂.length = seedBytes)
    (hi₁ : i₁ < 2 ^ 32) (hi₂ : i₂ < 2 ^ 32) :
    walletAccountPreimage seed₁ schemeMlDsa44 i₁ ≠ walletAccountPreimage seed₂ schemeRescueKey i₂ := by
  intro heq
  have h := (walletAccount_injective hs₁ hs₂ (by decide) (by decide) hi₁ hi₂).1 heq
  exact absurd h.2.1 (by decide)

theorem policyOverride_injective (s₁ s₂ : List Nat) :
    policyOverridePreimage s₁ = policyOverridePreimage s₂ ↔ s₁ = s₂ := by
  constructor
  · intro heq; exact ((taggedInput_injective _ _ _ _).1 heq).2
  · rintro rfl; rfl

theorem policyOverride_disjoint_policyAction (secret stopRoot actionSalt : List Nat) :
    policyOverridePreimage secret ≠ policyActionPreimage stopRoot actionSalt :=
  distinct_roles_disjoint_preimage (r₁ := .policyOverrideV1) (r₂ := .policyActionV1) _ _ (by decide)

theorem policyAction_injective {r₁ s₁ r₂ s₂ : List Nat}
    (hr₁ : r₁.length = 32) (hr₂ : r₂.length = 32) :
    policyActionPreimage r₁ s₁ = policyActionPreimage r₂ s₂ ↔ r₁ = r₂ ∧ s₁ = s₂ := by
  constructor
  · intro heq
    have hpay := ((taggedInput_injective _ _ _ _).1 heq).2
    exact List.append_inj hpay (hr₁.trans hr₂.symm)
  · rintro ⟨rfl, rfl⟩
    rfl

theorem accountAddress_rescue_unified (pk : List Nat) :
    accountAddressPreimage schemeRescue pk = accountAddressPreimage schemeRescueKey pk := by
  simp [accountAddressPreimage, accountScheme, schemeRescue, schemeRescueKey]

theorem accountAddress_injective {sc₁ sc₂ : Nat} {pk₁ pk₂ : List Nat}
    (hsc₁ : sc₁ < 2 ^ 16) (hsc₂ : sc₂ < 2 ^ 16) :
    accountAddressPreimage sc₁ pk₁ = accountAddressPreimage sc₂ pk₂ ↔
      accountScheme sc₁ = accountScheme sc₂ ∧ pk₁ = pk₂ := by
  constructor
  · intro heq
    have hpay := ((taggedInput_injective _ _ _ _).1 heq).2
    have ⟨hsc, hpk⟩ := List.append_inj hpay (by simp [encodeBE_length])
    have ha₁ : accountScheme sc₁ < 256 ^ 2 := by
      unfold accountScheme; split <;> simp [schemeRescueKey] <;> omega
    have ha₂ : accountScheme sc₂ < 256 ^ 2 := by
      unfold accountScheme; split <;> simp [schemeRescueKey] <;> omega
    exact ⟨encodeBE_injective ha₁ ha₂ hsc, hpk⟩
  · rintro ⟨hsc, rfl⟩
    simp [accountAddressPreimage, hsc]

theorem accountAddress_plain_disjoint_rescue (pk₁ pk₂ : List Nat) :
    accountAddressPreimage schemeMlDsa44 pk₁ ≠ accountAddressPreimage schemeRescueKey pk₂ ∧
    accountAddressPreimage schemeMlDsa44 pk₁ ≠ accountAddressPreimage schemeRescue pk₂ := by
  constructor
  · intro heq
    have h := ((accountAddress_injective (by decide) (by decide)).1 heq).1
    simp [accountScheme, schemeMlDsa44, schemeRescueKey, schemeRescue] at h
  · intro heq
    have h := ((accountAddress_injective (by decide) (by decide)).1 heq).1
    simp [accountScheme, schemeMlDsa44, schemeRescueKey, schemeRescue] at h

end Ghost.ClientCrypto

#print axioms Ghost.ClientCrypto.encodeRadix_length
#print axioms Ghost.ClientCrypto.encodeRadix_valid
#print axioms Ghost.ClientCrypto.decodeRadix_append
#print axioms Ghost.ClientCrypto.decodeRadix_lt
#print axioms Ghost.ClientCrypto.decodeRadix_encodeRadix
#print axioms Ghost.ClientCrypto.encodeRadix_decodeRadix
#print axioms Ghost.ClientCrypto.encodeRadix_injective
#print axioms Ghost.ClientCrypto.encodeBE_length
#print axioms Ghost.ClientCrypto.encodeBE_valid
#print axioms Ghost.ClientCrypto.encodeBE_injective
#print axioms Ghost.ClientCrypto.isPrefixBool_iff
#print axioms Ghost.ClientCrypto.allRoles_complete
#print axioms Ghost.ClientCrypto.tagBytes_valid
#print axioms Ghost.ClientCrypto.tagBytes_injective
#print axioms Ghost.ClientCrypto.tagBytes_prefix_free
#print axioms Ghost.ClientCrypto.taggedInput_injective
#print axioms Ghost.ClientCrypto.distinct_roles_disjoint_preimage
#print axioms Ghost.ClientCrypto.keyDerive_injective
#print axioms Ghost.ClientCrypto.blinding_distinct_indices
#print axioms Ghost.ClientCrypto.keyCheck_words_disjoint_digits
#print axioms Ghost.ClientCrypto.noteTag_disjoint_noteLookup
#print axioms Ghost.ClientCrypto.noteTag_injective
#print axioms Ghost.ClientCrypto.noteLookup_injective
#print axioms Ghost.ClientCrypto.coinFingerprint_disjoint_dataFingerprint
#print axioms Ghost.ClientCrypto.coinCommitment_disjoint_dataCommitment
#print axioms Ghost.ClientCrypto.coinMarker_disjoint_dataMarker
#print axioms Ghost.ClientCrypto.coinFingerprint_injective
#print axioms Ghost.ClientCrypto.dataFingerprint_injective
#print axioms Ghost.ClientCrypto.coinMarker_injective
#print axioms Ghost.ClientCrypto.dataMarker_injective
#print axioms Ghost.ClientCrypto.guardSecret_injective
#print axioms Ghost.ClientCrypto.walletAccount_injective
#print axioms Ghost.ClientCrypto.walletSeed_roles_disjoint
#print axioms Ghost.ClientCrypto.plain_vs_rescue_account_seed_disjoint
#print axioms Ghost.ClientCrypto.policyOverride_injective
#print axioms Ghost.ClientCrypto.policyOverride_disjoint_policyAction
#print axioms Ghost.ClientCrypto.policyAction_injective
#print axioms Ghost.ClientCrypto.accountAddress_rescue_unified
#print axioms Ghost.ClientCrypto.accountAddress_injective
#print axioms Ghost.ClientCrypto.accountAddress_plain_disjoint_rescue
