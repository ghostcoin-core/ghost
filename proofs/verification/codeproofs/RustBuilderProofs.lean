/- Code-level L8 statement builder, BabyBear Montgomery embedding,
   bounded decoder safety, amount conservation, and Rust header-guard proofs
   directly over the AST-translated Rust functions in ExtractedRust.lean. -/
import ExtractedRust

namespace Ghost.CodeProofs.Rust

/-! ## 1. Amount guard & limb encoding (`proofs/src/amount.rs`) -/

def bigEndianValue (bytes : List Nat) : Nat :=
  bytes.foldl (fun acc b => acc * 256 + b) 0

def limbSum (word : List Nat) : Nat :=
  limb word 0 +
  limb word 1 * 2^16 +
  limb word 2 * 2^32 +
  limb word 3 * 2^48 +
  limb word 4 * 2^64 +
  limb word 5 * 2^80

theorem amount_is_valid_iff (word : List Nat) :
    amount_is_valid word = true ↔
      ∀ i, i < AMOUNT_HIGH_BYTES → (hi : i < word.length) → word[i] = 0 := by
  unfold amount_is_valid
  rw [List.all_eq_true]
  constructor
  · intro h i hi hlen
    have hlen' : i < (word.take AMOUNT_HIGH_BYTES).length := by
      rw [List.length_take]; omega
    have hmem : (word.take AMOUNT_HIGH_BYTES)[i] ∈ word.take AMOUNT_HIGH_BYTES :=
      List.getElem_mem hlen'
    have h0 := h _ hmem
    have heq : (word.take AMOUNT_HIGH_BYTES)[i] = word[i] := List.getElem_take
    rw [heq] at h0
    simpa using h0
  · intro h x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hi_high : i < AMOUNT_HIGH_BYTES := by
      rw [List.length_take] at hi; omega
    have hi_word : i < word.length := by
      rw [List.length_take] at hi; omega
    have heq : (word.take AMOUNT_HIGH_BYTES)[i] = word[i] := List.getElem_take
    rw [heq, h i hi_high hi_word]
    decide

theorem amount_rejects_nonzero_high_byte {word : List Nat} {i : Nat}
    (hi : i < AMOUNT_HIGH_BYTES) (hlen : i < word.length) (hnz : word[i] ≠ 0) :
    amount_is_valid word = false := by
  cases h : amount_is_valid word with
  | false => rfl
  | true =>
    exfalso
    exact hnz ((amount_is_valid_iff word).mp h i hi hlen)

theorem verify_rejects_invalid_out (digestFn : List Nat → List Nat)
    (starkVerify : Option (List Nat) → List Nat → Except ProofError Unit)
    (params : ChainParams) (tx : CoinRevealV2) (proof : List Nat)
    {i : Nat} (hi : i < AMOUNT_HIGH_BYTES) (hlen : i < tx.out.length) (hnz : tx.out[i] ≠ 0) :
    verify_coin_reveal_v2 digestFn starkVerify params tx proof =
      Except.error ProofError.amountOutOfRange := by
  have hbad := amount_rejects_nonzero_high_byte hi hlen hnz
  simp [verify_coin_reveal_v2, hbad]

theorem verify_rejects_invalid_fee (digestFn : List Nat → List Nat)
    (starkVerify : Option (List Nat) → List Nat → Except ProofError Unit)
    (params : ChainParams) (tx : CoinRevealV2) (proof : List Nat)
    {i : Nat} (hi : i < AMOUNT_HIGH_BYTES) (hlen : i < tx.fee.length) (hnz : tx.fee[i] ≠ 0) :
    verify_coin_reveal_v2 digestFn starkVerify params tx proof =
      Except.error ProofError.amountOutOfRange := by
  have hbad := amount_rejects_nonzero_high_byte hi hlen hnz
  simp [verify_coin_reveal_v2, hbad]

theorem verify_rejects_zero_remainder_tag (digestFn : List Nat → List Nat)
    (starkVerify : Option (List Nat) → List Nat → Except ProofError Unit)
    (params : ChainParams) (tx : CoinRevealV2) (proof : List Nat)
    (hout : amount_is_valid tx.out = true) (hfee : amount_is_valid tx.fee = true)
    (htag : tx.remainder_tag = List.replicate REMAINDER_TAG_BYTES 0) :
    verify_coin_reveal_v2 digestFn starkVerify params tx proof =
      Except.error ProofError.zeroRemainderTag := by
  simp [verify_coin_reveal_v2, hout, hfee, htag]

private theorem shift8_lor_eq_mul_add {a b : Nat} (hb : b < 256) :
    ((a <<< 8) ||| b) = a * 256 + b := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, Nat.shiftLeft_eq, show a * 2^8 + b = 2^8 * a + b by omega,
      Nat.testBit_two_pow_mul_add _ hb]
  by_cases hk : k < 8
  · rw [if_pos hk]
    have hzero : (a * 2^8).testBit k = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
      simp [Nat.not_le.mpr hk]
    simp [hzero]
  · rw [if_neg hk]
    have hle : 8 ≤ k := by omega
    have hb0 : b.testBit k = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
    have ha : (a * 2^8).testBit k = a.testBit (k - 8) := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
      simp [hle]
    simp [hb0, ha]

theorem limb_eq_bytes {word : List Nat} {j : Nat} (hj : j < AMOUNT_LIMBS)
    (hlo : word.getD (31 - 2 * j) 0 < 256) :
    limb word j = word.getD (30 - 2 * j) 0 * 256 + word.getD (31 - 2 * j) 0 := by
  have hk : AMOUNT_LIMBS - 1 - j < AMOUNT_LIMBS := by
    unfold AMOUNT_LIMBS at *; omega
  have h1 : AMOUNT_HIGH_BYTES + 2 * (AMOUNT_LIMBS - 1 - j) = 30 - 2 * j := by
    unfold AMOUNT_HIGH_BYTES AMOUNT_LIMBS at *; omega
  have h2 : 30 - 2 * j + 1 = 31 - 2 * j := by
    unfold AMOUNT_LIMBS at hj; omega
  unfold limb amount_limbs
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  simp only [Option.map_some, Option.getD_some, h1, h2]
  exact shift8_lor_eq_mul_add hlo

theorem limb_bytes_range {j : Nat} (hj : j < AMOUNT_LIMBS) :
    (limb_bytes j).1 ≥ AMOUNT_HIGH_BYTES ∧ (limb_bytes j).2 = (limb_bytes j).1 + 1 ∧
      (limb_bytes j).2 < 32 := by
  unfold limb_bytes AMOUNT_LIMBS AMOUNT_HIGH_BYTES at *
  omega

private def conservationStep (v out rem fee : List Nat) (st : List Nat × Nat) (j : Nat) :
    Option (List Nat × Nat) := do
  let left := limb out j + limb rem j + limb fee j + st.2
  let diff ← checkedSubNat left (limb v j)
  if diff % (1 <<< 16) != 0 then
    none
  else
    let carry := diff >>> 16
    if carry > 2 then
      none
    else
      let carries := if j + 1 < AMOUNT_LIMBS then st.1.set j carry else st.1
      some (carries, carry)

private theorem conservationStep_spec {v out rem fee : List Nat}
    {st st' : List Nat × Nat} {j : Nat}
    (h : conservationStep v out rem fee st j = some st') :
    limb out j + limb rem j + limb fee j + st.2 = limb v j + 65536 * st'.2 ∧ st'.2 ≤ 2 := by
  unfold conservationStep checkedSubNat at h
  simp only [bind, Option.bind] at h
  by_cases hlt : limb out j + limb rem j + limb fee j + st.2 < limb v j
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte] at h
    have hshift : (1 <<< 16 : Nat) = 65536 := by decide
    rw [hshift] at h
    split at h
    · cases h
    · rename_i hmod
      split at h
      · cases h
      · rename_i hgt
        cases h
        dsimp only
        have hrem : (limb out j + limb rem j + limb fee j + st.2 - limb v j) % 65536 = 0 := by
          simpa using hmod
        have hdiv : (limb out j + limb rem j + limb fee j + st.2 - limb v j) >>> 16 =
            (limb out j + limb rem j + limb fee j + st.2 - limb v j) / 65536 :=
          Nat.shiftRight_eq_div_pow _ 16
        have hle : (limb out j + limb rem j + limb fee j + st.2 - limb v j) >>> 16 ≤ 2 := by
          omega
        refine ⟨?_, hle⟩
        rw [hdiv]
        have hdm := Nat.div_add_mod (limb out j + limb rem j + limb fee j + st.2 - limb v j) 65536
        omega

private theorem option_bind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem conservation_carries_implies_equation {v out rem fee carries : List Nat}
    (h : conservation_carries v out rem fee = some carries) :
    amount_is_valid v = true ∧ amount_is_valid out = true ∧
    amount_is_valid rem = true ∧ amount_is_valid fee = true ∧
    limbSum out + limbSum rem + limbSum fee = limbSum v := by
  unfold conservation_carries at h
  cases hv : ([v, out, rem, fee].all amount_is_valid) with
  | false => simp [hv] at h
  | true =>
    have hvalid : amount_is_valid v = true ∧ amount_is_valid out = true ∧
        amount_is_valid rem = true ∧ amount_is_valid fee = true := by
      simpa [List.all_cons] using hv
    refine ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2, ?_⟩
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hbind : ((List.range AMOUNT_LIMBS).foldlM (conservationStep v out rem fee)
        (List.replicate CARRIES 0, 0) >>= fun st =>
        if (st.2 == 0) then some st.1 else none) = some carries := h
    obtain ⟨st6, hfold, hfin⟩ := option_bind_eq_some hbind
    have hc6 : st6.2 = 0 := by
      by_cases h0 : (st6.2 == 0)
      · exact beq_iff_eq.mp h0
      · simp [h0] at hfin
    have hrange : List.range AMOUNT_LIMBS = [0, 1, 2, 3, 4, 5] := by decide
    rw [hrange] at hfold
    simp only [List.foldlM_cons, List.foldlM_nil] at hfold
    obtain ⟨st1, hs0, hfold⟩ := option_bind_eq_some hfold
    obtain ⟨st2, hs1, hfold⟩ := option_bind_eq_some hfold
    obtain ⟨st3, hs2, hfold⟩ := option_bind_eq_some hfold
    obtain ⟨st4, hs3, hfold⟩ := option_bind_eq_some hfold
    obtain ⟨st5, hs4, hfold⟩ := option_bind_eq_some hfold
    obtain ⟨st6', hs5, hpure⟩ := option_bind_eq_some hfold
    cases hpure
    have e0 := (conservationStep_spec hs0).1
    have e1 := (conservationStep_spec hs1).1
    have e2 := (conservationStep_spec hs2).1
    have e3 := (conservationStep_spec hs3).1
    have e4 := (conservationStep_spec hs4).1
    have e5 := (conservationStep_spec hs5).1
    rw [hc6] at e5
    unfold limbSum
    omega

/-! ## 2. Code-level L8 statement byte builder (`binding.rs`, `reveal_v2.rs`) -/

def layoutContiguous : List LayoutField → Nat → Bool
  | [], _ => true
  | f :: rest, cur => (f.offset == cur) && layoutContiguous rest (cur + f.width)

theorem coin_reveal_v2_layout_contiguous :
    layoutContiguous COIN_REVEAL_V2_LAYOUT 0 = true ∧
    fields_len COIN_REVEAL_V2_LAYOUT = 623 := by
  decide

structure WellShapedParams (p : ChainParams) : Prop where
  chain_id_len : p.chain_id.length = 8
  version_len : p.version.length = 2
  domain_len : p.domain.length = 32

structure WellShapedTx (tx : CoinRevealV2) : Prop where
  root_len : tx.root.length = 32
  marker_len : tx.marker.length = 32
  remainder_len : tx.remainder.length = 32
  recipient_len : tx.recipient.length = 20
  out_len : tx.out.length = 32
  fee_len : tx.fee.length = 32
  remainder_note_len : tx.remainder_note.length = 380
  remainder_tag_len : tx.remainder_tag.length = 16

def expectedChainParamBytes (p : ChainParams) : List Nat :=
  p.chain_id ++ p.version ++ p.domain

def expectedHeaderBytes : List Nat :=
  [STATEMENT_COIN_REVEAL, STATEMENT_VERSION_2] ++ COIN_V2 ++ [PURPOSE_SPEND]

def expectedStatementBytes (tx : CoinRevealV2) : List Nat :=
  tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient ++
    tx.out ++ tx.fee ++ tx.remainder_note ++ tx.remainder_tag

def expectedFieldBytes (p : ChainParams) (tx : CoinRevealV2) : List Nat :=
  expectedChainParamBytes p ++ expectedHeaderBytes ++ expectedStatementBytes tx

theorem expected_component_lengths {p : ChainParams} {tx : CoinRevealV2}
    (hp : WellShapedParams p) (htx : WellShapedTx tx) :
    (expectedChainParamBytes p).length = 42 ∧
    expectedHeaderBytes.length = 5 ∧
    (expectedStatementBytes tx).length = 576 ∧
    (expectedFieldBytes p tx).length = 623 := by
  simp only [expectedChainParamBytes, expectedHeaderBytes, expectedStatementBytes,
    expectedFieldBytes, COIN_V2, List.length_append, List.length_cons, List.length_nil,
    hp.chain_id_len, hp.version_len, hp.domain_len,
    htx.root_len, htx.marker_len, htx.remainder_len, htx.recipient_len,
    htx.out_len, htx.fee_len, htx.remainder_note_len, htx.remainder_tag_len]
  decide

private theorem writeSlice_prefix {prefix_ : List Nat} {src : List Nat} {n : Nat} :
    writeSlice (prefix_ ++ List.replicate n 0) prefix_.length src =
      prefix_ ++ src ++ List.replicate (n - src.length) 0 := by
  unfold writeSlice
  rw [List.take_left, List.drop_append]
  have h1 : prefix_.length + src.length - prefix_.length = src.length := by omega
  rw [List.drop_eq_nil_of_le (by omega), List.nil_append, h1, List.drop_replicate]

theorem coin_reveal_v2_fields_exact {p : ChainParams} {tx : CoinRevealV2}
    (hp : WellShapedParams p) (htx : WellShapedTx tx) :
    coin_reveal_v2_fields p tx = some (expectedFieldBytes p tx) := by
  have hcid := hp.chain_id_len
  have hver := hp.version_len
  have hdom := hp.domain_len
  have hroot := htx.root_len
  have hmark := htx.marker_len
  have hrem := htx.remainder_len
  have hrec := htx.recipient_len
  have hout := htx.out_len
  have hfee := htx.fee_len
  have hnote := htx.remainder_note_len
  have htag := htx.remainder_tag_len
  have hfl : fields_len COIN_REVEAL_V2_LAYOUT = 623 := by decide
  have hlen15 : COIN_REVEAL_V2_LAYOUT.length = 15 := by decide
  have hfalse : List.replicate 15 false =
      [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] := rfl
  unfold coin_reveal_v2_fields FieldWriter.with_version FieldWriter.untyped
  rw [hfl, hlen15, hfalse]
  simp only [FieldWriter.put, COIN_REVEAL_V2_LAYOUT,
    NOTE_V3_BYTES, REMAINDER_TAG_BYTES, STATEMENT_COIN_REVEAL, STATEMENT_VERSION_2,
    COIN_V2, PURPOSE_SPEND, bind, Option.bind,
    List.findIdx?_cons, Option.map_some, beq_iff_eq, String.reduceEq,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_zero, List.getD_cons_succ,
    List.set_cons_zero, List.set_cons_succ,
    List.length_cons, List.length_nil, hcid, hver, hdom, hroot, hmark, hrem, hrec,
    hout, hfee, hnote, htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold FieldWriter.finish
  simp only [List.all_cons, List.all_nil, id_eq, Bool.and_true, ↓reduceIte]
  rw [show (227 + 380 : Nat) = 607 by decide]
  have step1 : writeSlice (List.replicate 623 0) 0 p.chain_id =
      p.chain_id ++ List.replicate 615 0 := by
    have := writeSlice_prefix (prefix_ := []) (src := p.chain_id) (n := 623)
    simpa [hcid] using this
  rw [step1]
  have step2 : writeSlice (p.chain_id ++ List.replicate 615 0) 8 p.version =
      (p.chain_id ++ p.version) ++ List.replicate 613 0 := by
    rw [← hcid]
    have := writeSlice_prefix (prefix_ := p.chain_id) (src := p.version) (n := 615)
    simpa [hver] using this
  rw [step2]
  have l2 : (p.chain_id ++ p.version).length = 10 := by simp [hcid, hver]
  have step3 : writeSlice ((p.chain_id ++ p.version) ++ List.replicate 613 0) 10 p.domain =
      (p.chain_id ++ p.version ++ p.domain) ++ List.replicate 581 0 := by
    rw [← l2]
    have := writeSlice_prefix (prefix_ := p.chain_id ++ p.version) (src := p.domain) (n := 613)
    simpa [hdom, List.append_assoc] using this
  rw [step3]
  have l3 : (p.chain_id ++ p.version ++ p.domain).length = 42 := by simp [hcid, hver, hdom]
  have step4 : writeSlice ((p.chain_id ++ p.version ++ p.domain) ++ List.replicate 581 0) 42 [1] =
      (p.chain_id ++ p.version ++ p.domain ++ [1]) ++ List.replicate 580 0 := by
    rw [← l3]
    have := writeSlice_prefix (prefix_ := p.chain_id ++ p.version ++ p.domain) (src := [1]) (n := 581)
    simpa [List.append_assoc] using this
  rw [step4]
  have l4 : (p.chain_id ++ p.version ++ p.domain ++ [1]).length = 43 := by simp [hcid, hver, hdom]
  have step5 : writeSlice ((p.chain_id ++ p.version ++ p.domain ++ [1]) ++ List.replicate 580 0) 43 [2] =
      (p.chain_id ++ p.version ++ p.domain ++ [1, 2]) ++ List.replicate 579 0 := by
    rw [← l4]
    have := writeSlice_prefix (prefix_ := p.chain_id ++ p.version ++ p.domain ++ [1]) (src := [2]) (n := 580)
    simpa [List.append_assoc] using this
  rw [step5]
  have l5 : (p.chain_id ++ p.version ++ p.domain ++ [1, 2]).length = 44 := by simp [hcid, hver, hdom]
  have step6 : writeSlice ((p.chain_id ++ p.version ++ p.domain ++ [1, 2]) ++ List.replicate 579 0) 46 [1] =
      (p.chain_id ++ p.version ++ p.domain ++ [1, 2] ++ [0, 0] ++ [1]) ++ List.replicate 576 0 := by
    have hrep : List.replicate 579 0 = [0, 0] ++ List.replicate 577 0 := rfl
    rw [hrep, ← List.append_assoc]
    have l5' : (p.chain_id ++ p.version ++ p.domain ++ [1, 2] ++ [0, 0]).length = 46 := by
      simp [hcid, hver, hdom]
    rw [← l5']
    have := writeSlice_prefix (prefix_ := p.chain_id ++ p.version ++ p.domain ++ [1, 2] ++ [0, 0])
      (src := [1]) (n := 577)
    simpa [List.append_assoc] using this
  rw [step6]
  have step7 : writeSlice ((p.chain_id ++ p.version ++ p.domain ++ [1, 2] ++ [0, 0] ++ [1]) ++ List.replicate 576 0) 44 [2, 1] =
      (p.chain_id ++ p.version ++ p.domain ++ [1, 2, 2, 1, 1]) ++ List.replicate 576 0 := by
    unfold writeSlice
    have hl : (p.chain_id ++ p.version ++ p.domain ++ [1, 2]).length = 44 := l5
    have hrew : (p.chain_id ++ p.version ++ p.domain ++ [1, 2] ++ [0, 0] ++ [1]) ++ List.replicate 576 0 =
        (p.chain_id ++ p.version ++ p.domain ++ [1, 2]) ++ ([0, 0] ++ ([1] ++ List.replicate 576 0)) := by
      simp [List.append_assoc]
    rw [hrew, ← hl, List.take_left, List.drop_append]
    simp only [List.length_cons, List.length_nil]
    have hdrop1 : (p.chain_id ++ p.version ++ p.domain ++ [1, 2]).drop
        ((p.chain_id ++ p.version ++ p.domain ++ [1, 2]).length + 2) = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [hdrop1, List.nil_append, Nat.add_sub_cancel_left]
    simp [List.append_assoc]
  rw [step7]
  let hdr := p.chain_id ++ p.version ++ p.domain ++ [1, 2, 2, 1, 1]
  have lhdr : hdr.length = 47 := by simp [hdr, hcid, hver, hdom]
  have step8 : writeSlice (hdr ++ List.replicate 576 0) 47 tx.root =
      (hdr ++ tx.root) ++ List.replicate 544 0 := by
    rw [← lhdr]
    have := writeSlice_prefix (prefix_ := hdr) (src := tx.root) (n := 576)
    simpa [hroot] using this
  change some (writeSlice (writeSlice (writeSlice (writeSlice (writeSlice (writeSlice (writeSlice (writeSlice
    (hdr ++ List.replicate 576 0) 47 tx.root) 79 tx.marker) 111 tx.remainder) 143 tx.recipient)
    163 tx.out) 195 tx.fee) 227 tx.remainder_note) 607 tx.remainder_tag) = some (expectedFieldBytes p tx)
  rw [step8]
  have l8 : (hdr ++ tx.root).length = 79 := by simp [lhdr, hroot]
  have step9 : writeSlice ((hdr ++ tx.root) ++ List.replicate 544 0) 79 tx.marker =
      (hdr ++ tx.root ++ tx.marker) ++ List.replicate 512 0 := by
    rw [← l8]
    have := writeSlice_prefix (prefix_ := hdr ++ tx.root) (src := tx.marker) (n := 544)
    simpa [hmark, List.append_assoc] using this
  rw [step9]
  have l9 : (hdr ++ tx.root ++ tx.marker).length = 111 := by simp [lhdr, hroot, hmark]
  have step10 : writeSlice ((hdr ++ tx.root ++ tx.marker) ++ List.replicate 512 0) 111 tx.remainder =
      (hdr ++ tx.root ++ tx.marker ++ tx.remainder) ++ List.replicate 480 0 := by
    rw [← l9]
    have := writeSlice_prefix (prefix_ := hdr ++ tx.root ++ tx.marker) (src := tx.remainder) (n := 512)
    simpa [hrem, List.append_assoc] using this
  rw [step10]
  have l10 : (hdr ++ tx.root ++ tx.marker ++ tx.remainder).length = 143 := by
    simp [lhdr, hroot, hmark, hrem]
  have step11 : writeSlice ((hdr ++ tx.root ++ tx.marker ++ tx.remainder) ++ List.replicate 480 0) 143 tx.recipient =
      (hdr ++ tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient) ++ List.replicate 460 0 := by
    rw [← l10]
    have := writeSlice_prefix (prefix_ := hdr ++ tx.root ++ tx.marker ++ tx.remainder) (src := tx.recipient) (n := 480)
    simpa [hrec, List.append_assoc] using this
  rw [step11]
  have l11 : (hdr ++ tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient).length = 163 := by
    simp [lhdr, hroot, hmark, hrem, hrec]
  have step12 : writeSlice ((hdr ++ tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient) ++ List.replicate 460 0) 163 tx.out =
      (hdr ++ tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient ++ tx.out) ++ List.replicate 428 0 := by
    rw [← l11]
    have := writeSlice_prefix (prefix_ := hdr ++ tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient) (src := tx.out) (n := 460)
    simpa [hout, List.append_assoc] using this
  rw [step12]
  have l12 : (hdr ++ tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient ++ tx.out).length = 195 := by
    simp [lhdr, hroot, hmark, hrem, hrec, hout]
  have step13 : writeSlice ((hdr ++ tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient ++ tx.out) ++ List.replicate 428 0) 195 tx.fee =
      (hdr ++ tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient ++ tx.out ++ tx.fee) ++ List.replicate 396 0 := by
    rw [← l12]
    have := writeSlice_prefix (prefix_ := hdr ++ tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient ++ tx.out) (src := tx.fee) (n := 428)
    simpa [hfee, List.append_assoc] using this
  rw [step13]
  have l13 : (hdr ++ tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient ++ tx.out ++ tx.fee).length = 227 := by
    simp [lhdr, hroot, hmark, hrem, hrec, hout, hfee]
  have step14 : writeSlice ((hdr ++ tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient ++ tx.out ++ tx.fee) ++ List.replicate 396 0) 227 tx.remainder_note =
      (hdr ++ tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient ++ tx.out ++ tx.fee ++ tx.remainder_note) ++ List.replicate 16 0 := by
    rw [← l13]
    have := writeSlice_prefix (prefix_ := hdr ++ tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient ++ tx.out ++ tx.fee) (src := tx.remainder_note) (n := 396)
    simpa [hnote, List.append_assoc] using this
  rw [step14]
  have l14 : (hdr ++ tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient ++ tx.out ++ tx.fee ++ tx.remainder_note).length = 607 := by
    simp [lhdr, hroot, hmark, hrem, hrec, hout, hfee, hnote]
  have step15 : writeSlice ((hdr ++ tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient ++ tx.out ++ tx.fee ++ tx.remainder_note) ++ List.replicate 16 0) 607 tx.remainder_tag =
      (hdr ++ tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient ++ tx.out ++ tx.fee ++ tx.remainder_note ++ tx.remainder_tag) := by
    rw [← l14]
    have := writeSlice_prefix (prefix_ := hdr ++ tx.root ++ tx.marker ++ tx.remainder ++ tx.recipient ++ tx.out ++ tx.fee ++ tx.remainder_note) (src := tx.remainder_tag) (n := 16)
    simpa [htag, List.append_assoc] using this
  rw [step15]
  congr 1
  simp [hdr, expectedFieldBytes, expectedChainParamBytes, expectedHeaderBytes,
    expectedStatementBytes, STATEMENT_COIN_REVEAL, STATEMENT_VERSION_2, COIN_V2, PURPOSE_SPEND,
    List.append_assoc]

theorem coin_reveal_v2_public_values_exact (digestFn : List Nat → List Nat)
    {p : ChainParams} {tx : CoinRevealV2}
    (hp : WellShapedParams p) (htx : WellShapedTx tx)
    (hdig : (digestFn (expectedFieldBytes p tx)).length = 32) :
    coin_reveal_v2_public_values digestFn p tx =
      some (expectedFieldBytes p tx ++ digestFn (expectedFieldBytes p tx)) ∧
    (expectedFieldBytes p tx ++ digestFn (expectedFieldBytes p tx)).length = 655 := by
  have hfields := coin_reveal_v2_fields_exact hp htx
  have hlen := (expected_component_lengths hp htx).2.2.2
  refine ⟨?_, ?_⟩
  · simp [coin_reveal_v2_public_values, hfields]
  · simp [List.length_append, hlen, hdig]

private theorem append_eq_of_length_eq {α : Type} {a₁ a₂ b₁ b₂ : List α}
    (hlen : a₁.length = a₂.length) (heq : a₁ ++ b₁ = a₂ ++ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    have h := congrArg (List.take a₁.length) heq
    rw [List.take_left, hlen, List.take_left] at h
    exact h
  subst ha
  exact ⟨rfl, List.append_cancel_left heq⟩

theorem coin_reveal_v2_fields_injective
    {p₁ p₂ : ChainParams} {tx₁ tx₂ : CoinRevealV2}
    (hp₁ : WellShapedParams p₁) (hp₂ : WellShapedParams p₂)
    (htx₁ : WellShapedTx tx₁) (htx₂ : WellShapedTx tx₂)
    (heq : coin_reveal_v2_fields p₁ tx₁ = coin_reveal_v2_fields p₂ tx₂) :
    p₁ = p₂ ∧ tx₁ = tx₂ := by
  rw [coin_reveal_v2_fields_exact hp₁ htx₁, coin_reveal_v2_fields_exact hp₂ htx₂] at heq
  have hbytes := Option.some.inj heq
  unfold expectedFieldBytes expectedChainParamBytes expectedHeaderBytes expectedStatementBytes at hbytes
  simp only [List.append_assoc] at hbytes
  obtain ⟨h1, hbytes⟩ := append_eq_of_length_eq (hp₁.chain_id_len.trans hp₂.chain_id_len.symm) hbytes
  obtain ⟨h2, hbytes⟩ := append_eq_of_length_eq (hp₁.version_len.trans hp₂.version_len.symm) hbytes
  obtain ⟨h3, hbytes⟩ := append_eq_of_length_eq (hp₁.domain_len.trans hp₂.domain_len.symm) hbytes
  obtain ⟨_, hbytes⟩ := append_eq_of_length_eq (a₁ := [STATEMENT_COIN_REVEAL, STATEMENT_VERSION_2] ++ COIN_V2 ++ [PURPOSE_SPEND]) rfl (by simpa [List.append_assoc] using hbytes)
  obtain ⟨h4, hbytes⟩ := append_eq_of_length_eq (htx₁.root_len.trans htx₂.root_len.symm) hbytes
  obtain ⟨h5, hbytes⟩ := append_eq_of_length_eq (htx₁.marker_len.trans htx₂.marker_len.symm) hbytes
  obtain ⟨h6, hbytes⟩ := append_eq_of_length_eq (htx₁.remainder_len.trans htx₂.remainder_len.symm) hbytes
  obtain ⟨h7, hbytes⟩ := append_eq_of_length_eq (htx₁.recipient_len.trans htx₂.recipient_len.symm) hbytes
  obtain ⟨h8, hbytes⟩ := append_eq_of_length_eq (htx₁.out_len.trans htx₂.out_len.symm) hbytes
  obtain ⟨h9, hbytes⟩ := append_eq_of_length_eq (htx₁.fee_len.trans htx₂.fee_len.symm) hbytes
  obtain ⟨h10, h11⟩ := append_eq_of_length_eq (htx₁.remainder_note_len.trans htx₂.remainder_note_len.symm) hbytes
  cases p₁; cases p₂; cases tx₁; cases tx₂
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8; subst h9; subst h10; subst h11
  exact ⟨rfl, rfl⟩

/-! ## 3. Canonical BabyBear embedding & Montgomery round-trip (`stark.rs`, Plonky3) -/

/-- Exact BabyBear Montgomery reduction `monty_reduce::<BabyBearParameters>`
    from `p3-monty-31/src/utils.rs`: maps `x ∈ [0, 2^32 * P)` to `x * 2^(-32) mod P`. -/
def montyReduce (x : Nat) : Nat :=
  let t := (x * BABYBEAR_MONTY_MU) % (2^32)
  let u := t * BABYBEAR_PRIME
  if x < u then
    ((2^64 + x - u) >>> 32 + BABYBEAR_PRIME) % (2^32)
  else
    (x - u) >>> 32

theorem babybear_monty_mu_identity :
    (BABYBEAR_PRIME * BABYBEAR_MONTY_MU) % (2^32) = 1 ∧
    BABYBEAR_PRIME < 2^31 ∧
    BABYBEAR_PRIME % 2 = 1 := by
  decide

theorem bb_from_u8_lt_prime (b : Nat) :
    bb_from_u8 b < BABYBEAR_PRIME := by
  unfold bb_from_u8
  exact Nat.mod_lt _ (by decide)

theorem monty_round_trip {x : Nat} (hx : x < BABYBEAR_PRIME) :
    montyReduce (bb_from_u8 x) = x := by
  let P : Nat := BABYBEAR_PRIME
  let R : Nat := 4294967296
  let MU : Nat := BABYBEAR_MONTY_MU
  have hPval : P = 2013265921 := rfl
  have hRval : R = 2^32 := rfl
  have hPMU : (P * MU) % R = 1 := by decide
  let y := bb_from_u8 x
  have hy_def : y = (x * R) % P := by
    simp [y, bb_from_u8, Nat.shiftLeft_eq, BABYBEAR_MONTY_BITS, R, P]
  have hy_lt : y < P := bb_from_u8_lt_prime x
  let t := (y * MU) % R
  have ht_lt : t < R := Nat.mod_lt _ (by decide)
  let u := t * P
  have hu_mod : u % R = y % R := by
    have h1 : u % R = ((y * MU) % R * P) % R := rfl
    rw [h1, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm MU P,
        ← Nat.mul_mod_mod, hPMU, Nat.mul_one]
  have hmain : montyReduce y < P ∧ (montyReduce y * R) % P = y := by
    unfold montyReduce
    change (if y < u then ((2^64 + y - u) >>> 32 + P) % R else (y - u) >>> 32) < P ∧
      ((if y < u then ((2^64 + y - u) >>> 32 + P) % R else (y - u) >>> 32) * R) % P = y
    by_cases hlt : y < u
    · rw [if_pos hlt]
      have hdiv_r : (u - y) % R = 0 := by
        have h1 := Nat.div_add_mod u R
        have h2 := Nat.div_add_mod y R
        rw [hu_mod] at h1
        have hdiff : u - y = R * (u / R - y / R) := by
          rw [Nat.mul_sub]; omega
        rw [hdiff, Nat.mul_mod_right]
      let q := (u - y) / R
      have hq_eq : u - y = q * R := by
        have hdm := Nat.div_add_mod (u - y) R
        rw [hdiv_r, Nat.add_zero, Nat.mul_comm] at hdm
        exact hdm.symm
      have hq_lt : q < P := by
        have hu_lt : u < R * P := Nat.mul_lt_mul_of_pos_right ht_lt (by decide)
        have h1 : q * R < P * R := by rw [Nat.mul_comm P R]; omega
        exact Nat.lt_of_mul_lt_mul_right h1
      have hq_pos : 0 < q := by
        cases hq : q with
        | zero => simp [hq] at hq_eq; omega
        | succ _ => exact Nat.succ_pos _
      have hhi : (2^64 + y - u) >>> 32 = R - q := by
        rw [Nat.shiftRight_eq_div_pow, ← hRval]
        have h64 : (2^64 : Nat) = R * R := by decide
        have heq : 2^64 + y - u = (R - q) * R := by
          rw [h64, Nat.sub_mul]
          omega
        rw [heq, Nat.mul_div_cancel _ (by decide : 0 < R)]
      have hval : ((2^64 + y - u) >>> 32 + P) % R = P - q := by
        rw [hhi]
        have hP_lt_R : P < R := by decide
        have hadd : R - q + P = (P - q) + R := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hval]
      refine ⟨by omega, ?_⟩
      have hsum : (P - q) * R + u = P * R + y := by
        rw [Nat.sub_mul]
        have : q * R ≤ P * R := Nat.mul_le_mul_right R (Nat.le_of_lt hq_lt)
        omega
      have hm := congrArg (· % P) hsum
      dsimp only [u] at hm
      rw [Nat.add_mul_mod_self_right, Nat.mul_comm P R, Nat.add_comm (R * P) y,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt] at hm
      exact hm
    · rw [if_neg hlt]
      have hdiv_r : (y - u) % R = 0 := by
        have h1 := Nat.div_add_mod u R
        have h2 := Nat.div_add_mod y R
        rw [hu_mod] at h1
        have hdiff : y - u = R * (y / R - u / R) := by
          rw [Nat.mul_sub]; omega
        rw [hdiff, Nat.mul_mod_right]
      let q := (y - u) / R
      have hq_eq : y - u = q * R := by
        have hdm := Nat.div_add_mod (y - u) R
        rw [hdiv_r, Nat.add_zero, Nat.mul_comm] at hdm
        exact hdm.symm
      have hhi : (y - u) >>> 32 = q := by
        rw [Nat.shiftRight_eq_div_pow, ← hRval, hq_eq, Nat.mul_div_cancel _ (by decide : 0 < R)]
      rw [hhi]
      have hq_lt : q < P := by
        have h1 : q * R < P * R := by
          have : y < P * R := Nat.lt_of_lt_of_le hy_lt (Nat.le_mul_of_pos_right P (by decide))
          omega
        exact Nat.lt_of_mul_lt_mul_right h1
      refine ⟨hq_lt, ?_⟩
      have hsum : q * R + u = y := by omega
      have hm := congrArg (· % P) hsum
      dsimp only [u] at hm
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt] at hm
      exact hm
  have hinvR : (R * 943718400) % P = 1 := by decide
  have hcongr : (montyReduce y * R) % P = (x * R) % P := by
    rw [hmain.2, hy_def]
  have hcancel : (montyReduce y * R * 943718400) % P = (x * R * 943718400) % P := by
    rw [Nat.mul_mod, hcongr, ← Nat.mul_mod]
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_mod (montyReduce y), hinvR,
      Nat.mul_mod x, hinvR, Nat.mul_one, Nat.mul_one,
      Nat.mod_mod, Nat.mod_mod,
      Nat.mod_eq_of_lt hmain.1, Nat.mod_eq_of_lt hx] at hcancel
  exact hcancel

private theorem map_montyReduce_from_u8 : ∀ (bs : List Nat),
    (∀ b ∈ bs, b < 256) → (bs.map (fun b => bb_from_u8 b)).map montyReduce = bs
  | [], _ => rfl
  | b :: bs, hbytes => by
    simp only [List.map_cons]
    have hb : b < BABYBEAR_PRIME := by
      have hlt := hbytes b (by simp)
      unfold BABYBEAR_PRIME; omega
    rw [monty_round_trip hb, map_montyReduce_from_u8 bs (fun x hx => hbytes x (by simp [hx]))]

theorem public_field_canonical_round_trip (pubBytes : List Nat)
    (hbytes : ∀ b ∈ pubBytes, b < 256) :
    (public_field pubBytes).length = pubBytes.length ∧
    (∀ f ∈ public_field pubBytes, f < BABYBEAR_PRIME) ∧
    (public_field pubBytes).map montyReduce = pubBytes := by
  unfold public_field
  refine ⟨List.length_map .., ?_, map_montyReduce_from_u8 pubBytes hbytes⟩
  intro f hf
  rw [List.mem_map] at hf
  obtain ⟨b, _, rfl⟩ := hf
  exact bb_from_u8_lt_prime b

/-! ## 4. Code-level bounded decoder safety (`proofs/src/bounded.rs`) -/

def BudgetValid (b : DeserializeBudget) : Prop :=
  b.max_seqs ≤ U64_MAX ∧ b.max_seq_len ≤ U64_MAX ∧
  b.max_elems ≤ U64_MAX ∧ b.max_depth ≤ U64_MAX

theorem shipped_budgets_valid :
    BudgetValid STARK_PROOF_BUDGET ∧ BudgetValid LAYER_PROOF_BUDGET := by
  unfold BudgetValid STARK_PROOF_BUDGET LAYER_PROOF_BUDGET U64_MAX
  dsimp only
  omega

theorem budget_enter_rejects_at_max (st : BudgetState) :
    BudgetState.enter st = none ↔ st.depth ≥ st.max_depth := by
  unfold BudgetState.enter
  by_cases h : st.depth ≥ st.max_depth <;> simp [h]

theorem budget_enter_no_overflow {st st' : BudgetState}
    (hmax : st.max_depth ≤ U64_MAX) (h : BudgetState.enter st = some st') :
    st'.depth = st.depth + 1 ∧ st'.depth ≤ st.max_depth ∧ st'.depth ≤ U64_MAX := by
  unfold BudgetState.enter at h
  by_cases hd : st.depth ≥ st.max_depth
  · simp [hd] at h
  · simp [hd] at h
    subst h
    dsimp only
    omega

theorem budget_leave_safe (st : BudgetState) :
    (BudgetState.leave st).depth ≤ st.depth := by
  unfold BudgetState.leave
  dsimp only
  omega

theorem budget_charge_seq_rejects_excess (st : BudgetState) (len : Nat)
    (h : st.remaining_seqs = 0 ∨ len > st.max_seq_len ∨ len > st.remaining_elems) :
    BudgetState.charge_seq st (some len) = none := by
  unfold BudgetState.charge_seq
  rcases h with h0 | h1 | h2
  · simp [h0]
  · by_cases h0 : st.remaining_seqs == 0
    · simp [h0]
    · simp [h0, h1]
  · by_cases h0 : st.remaining_seqs == 0
    · simp [h0]
    · simp [h0, h2]

theorem budget_charge_seq_safe {st st' : BudgetState} {hint : Option Nat}
    (h : BudgetState.charge_seq st hint = some st') :
    st'.remaining_seqs + 1 = st.remaining_seqs ∧
    st'.remaining_elems = st.remaining_elems ∧
    st'.depth = st.depth ∧
    st'.max_seq_len = st.max_seq_len ∧
    st'.max_depth = st.max_depth ∧
    (∀ len, hint = some len → len ≤ st.max_seq_len ∧ len ≤ st.remaining_elems) := by
  unfold BudgetState.charge_seq at h
  by_cases h0 : st.remaining_seqs == 0
  · simp [h0] at h
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    have hpos : st.remaining_seqs ≠ 0 := by simpa using h0
    cases hint with
    | none =>
      simp at h
      subst h
      dsimp only
      refine ⟨by omega, rfl, rfl, rfl, rfl, fun _ hc => by cases hc⟩
    | some len =>
      by_cases hex : (len > st.max_seq_len || len > st.remaining_elems)
      · simp [hex] at h
      · simp [hex] at h
        subst h
        dsimp only
        have hbounds : len ≤ st.max_seq_len ∧ len ≤ st.remaining_elems := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hex
          exact hex
        refine ⟨by omega, rfl, rfl, rfl, rfl, fun l hl => ?_⟩
        cases hl
        exact hbounds

theorem budget_charge_elem_rejects_excess (st : BudgetState) (seq_count : Nat)
    (h : seq_count ≥ st.max_seq_len ∨ st.remaining_elems = 0) :
    BudgetState.charge_elem st seq_count = none := by
  unfold BudgetState.charge_elem
  rcases h with h1 | h2
  · simp [h1]
  · simp [h2]

theorem budget_charge_elem_safe {st st' : BudgetState} {seq_count seq_count' : Nat}
    (hmax : st.max_seq_len ≤ U64_MAX)
    (h : BudgetState.charge_elem st seq_count = some (st', seq_count')) :
    seq_count' = seq_count + 1 ∧
    seq_count' ≤ st.max_seq_len ∧
    seq_count' ≤ U64_MAX ∧
    st'.remaining_elems + 1 = st.remaining_elems ∧
    st'.remaining_seqs = st.remaining_seqs ∧
    st'.depth = st.depth := by
  unfold BudgetState.charge_elem at h
  by_cases hex : (seq_count >= st.max_seq_len || st.remaining_elems == 0)
  · simp [hex] at h
  · simp [hex] at h
    obtain ⟨rfl, rfl⟩ := h
    dsimp only
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, Nat.not_le] at hex
    omega

theorem guard_seq_size_hint_bounded (st : BudgetState) (hint : Nat) :
    GuardSeq.capped_size_hint st hint ≤ st.max_seq_len ∧
    GuardSeq.capped_size_hint st hint ≤ st.remaining_elems ∧
    GuardSeq.capped_size_hint st hint ≤ hint := by
  unfold GuardSeq.capped_size_hint
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  · exact Nat.min_le_right _ _
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)

inductive BudgetOp where
  | enter
  | leave
  | chargeSeq (hint : Option Nat)
  | chargeElem (seqCount : Nat)

structure BudgetTraceState where
  st : BudgetState
  seqsUsed : Nat
  elemsUsed : Nat

def stepBudgetOp (s : BudgetTraceState) : BudgetOp → Option BudgetTraceState
  | .enter => (BudgetState.enter s.st).map fun st' => { s with st := st' }
  | .leave => some { s with st := BudgetState.leave s.st }
  | .chargeSeq hint =>
      (BudgetState.charge_seq s.st hint).map fun st' =>
        { s with st := st', seqsUsed := s.seqsUsed + 1 }
  | .chargeElem sc =>
      (BudgetState.charge_elem s.st sc).map fun (st', _) =>
        { s with st := st', elemsUsed := s.elemsUsed + 1 }

def runBudgetOps (s : BudgetTraceState) : List BudgetOp → Option BudgetTraceState
  | [] => some s
  | op :: rest => stepBudgetOp s op >>= fun s' => runBudgetOps s' rest

def BudgetInvariant (b : DeserializeBudget) (s : BudgetTraceState) : Prop :=
  s.st.max_seq_len = b.max_seq_len ∧
  s.st.max_depth = b.max_depth ∧
  s.seqsUsed + s.st.remaining_seqs = b.max_seqs ∧
  s.elemsUsed + s.st.remaining_elems = b.max_elems ∧
  s.st.depth ≤ b.max_depth

theorem budget_trace_safety (b : DeserializeBudget) (hb : BudgetValid b)
    (ops : List BudgetOp) (final : BudgetTraceState)
    (hrun : runBudgetOps { st := BudgetState.new b, seqsUsed := 0, elemsUsed := 0 } ops = some final) :
    BudgetInvariant b final ∧
    final.seqsUsed ≤ b.max_seqs ∧
    final.elemsUsed ≤ b.max_elems ∧
    final.st.depth ≤ b.max_depth ∧
    final.seqsUsed ≤ U64_MAX ∧
    final.elemsUsed ≤ U64_MAX ∧
    final.st.depth ≤ U64_MAX := by
  have step_pres : ∀ s op s', BudgetInvariant b s → stepBudgetOp s op = some s' → BudgetInvariant b s' := by
    intro s op s' hinv hstep
    cases op with
    | enter =>
      simp only [stepBudgetOp, Option.map_eq_some_iff] at hstep
      obtain ⟨st', hst', rfl⟩ := hstep
      have he := budget_enter_no_overflow (by rw [hinv.2.1]; exact hb.2.2.2) hst'
      unfold BudgetState.enter at hst'
      split at hst'; · cases hst'
      cases hst'
      simp only [BudgetInvariant] at hinv ⊢
      omega
    | leave =>
      simp only [stepBudgetOp, Option.some.injEq] at hstep
      subst hstep
      have hl := budget_leave_safe s.st
      simp only [BudgetInvariant, BudgetState.leave] at hinv ⊢
      omega
    | chargeSeq hint =>
      simp only [stepBudgetOp, Option.map_eq_some_iff] at hstep
      obtain ⟨st', hst', rfl⟩ := hstep
      have hc := budget_charge_seq_safe hst'
      simp only [BudgetInvariant] at hinv ⊢
      omega
    | chargeElem sc =>
      simp only [stepBudgetOp, Option.map_eq_some_iff] at hstep
      obtain ⟨⟨st', sc'⟩, hst', rfl⟩ := hstep
      have hc := budget_charge_elem_safe (by rw [hinv.1]; exact hb.2.1) hst'
      unfold BudgetState.charge_elem at hst'
      split at hst'; · cases hst'
      cases hst'
      simp only [BudgetInvariant] at hinv ⊢
      omega
  have run_pres : ∀ ops s final, BudgetInvariant b s → runBudgetOps s ops = some final → BudgetInvariant b final := by
    intro ops
    induction ops with
    | nil =>
      intro s final hinv hr
      simp [runBudgetOps] at hr
      subst hr; exact hinv
    | cons op rest ih =>
      intro s final hinv hr
      simp only [runBudgetOps, bind, Option.bind] at hr
      cases hstep : stepBudgetOp s op with
      | none => simp [hstep] at hr
      | some s' =>
        simp only [hstep] at hr
        exact ih s' final (step_pres s op s' hinv hstep) hr
  have hinit : BudgetInvariant b { st := BudgetState.new b, seqsUsed := 0, elemsUsed := 0 } := by
    simp [BudgetInvariant, BudgetState.new]
  have hfin := run_pres ops _ final hinit hrun
  have ⟨_, _, _, _, _⟩ := hfin
  have ⟨_, _, _, _⟩ := hb
  refine ⟨hfin, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ## 5. Code-level Rust header chain guards (`client/src/header_chain.rs`) -/

theorem header_params_valid :
    HeaderChainParams.is_valid HEADER_PARAMS_THIRTY_SECONDS = true ∧
    HeaderChainParams.is_valid HEADER_PARAMS_SIXTY_SECONDS = true := by
  decide

theorem rust_header_guard_iff {future_drift parent_number parent_time height block_time now : Nat}
    (hbt : block_time ≤ U64_MAX) :
    header_extension_and_time_guard future_drift parent_number parent_time height block_time now =
        Except.ok () ↔
      height = parent_number + 1 ∧
      parent_number + 1 ≤ U64_MAX ∧
      parent_time < block_time ∧
      block_time < TIMESTAMP_LIMIT ∧
      block_time ≤ now + future_drift := by
  unfold header_extension_and_time_guard checkedAddU64 satAddU64 TIMESTAMP_LIMIT U64_MAX at *
  have hlim : (1 <<< 63 : Nat) = 2^63 := by decide
  rw [hlim]
  constructor
  · intro hok
    by_cases h1 : parent_number + 1 ≤ 2^64 - 1
    · rw [if_pos h1] at hok
      by_cases h2 : parent_number + 1 = height
      · have hne : (some (parent_number + 1) != some height) = false := by simp [h2]
        rw [hne] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        by_cases h3 : block_time ≤ parent_time
        · rw [if_pos h3] at hok; cases hok
        · rw [if_neg h3] at hok
          by_cases h4 : block_time ≥ 2^63
          · rw [if_pos h4] at hok; cases hok
          · rw [if_neg h4] at hok
            by_cases h5 : block_time > Nat.min (now + future_drift) (2^64 - 1)
            · rw [if_pos h5] at hok; cases hok
            · have hmin : block_time ≤ Nat.min (now + future_drift) (2^64 - 1) := by omega
              have hle : block_time ≤ now + future_drift :=
                Nat.le_trans hmin (Nat.min_le_left _ _)
              exact ⟨h2.symm, h1, by omega, by omega, hle⟩
      · have hne : (some (parent_number + 1) != some height) = true := by simp [h2]
        rw [hne] at hok; cases hok
    · rw [if_neg h1] at hok; cases hok
  · intro ⟨hh, h1, h3, h4, h5⟩
    rw [if_pos h1]
    have hne : (some (parent_number + 1) != some height) = false := by simp [hh]
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [if_neg (by omega), if_neg (by omega)]
    have hmin : block_time ≤ Nat.min (now + future_drift) (2^64 - 1) :=
      Nat.le_min.mpr ⟨h5, hbt⟩
    rw [if_neg (by omega)]

end Ghost.CodeProofs.Rust

#print axioms Ghost.CodeProofs.Rust.amount_is_valid_iff
#print axioms Ghost.CodeProofs.Rust.amount_rejects_nonzero_high_byte
#print axioms Ghost.CodeProofs.Rust.verify_rejects_invalid_out
#print axioms Ghost.CodeProofs.Rust.verify_rejects_invalid_fee
#print axioms Ghost.CodeProofs.Rust.verify_rejects_zero_remainder_tag
#print axioms Ghost.CodeProofs.Rust.limb_eq_bytes
#print axioms Ghost.CodeProofs.Rust.limb_bytes_range
#print axioms Ghost.CodeProofs.Rust.conservation_carries_implies_equation
#print axioms Ghost.CodeProofs.Rust.coin_reveal_v2_layout_contiguous
#print axioms Ghost.CodeProofs.Rust.expected_component_lengths
#print axioms Ghost.CodeProofs.Rust.coin_reveal_v2_fields_exact
#print axioms Ghost.CodeProofs.Rust.coin_reveal_v2_public_values_exact
#print axioms Ghost.CodeProofs.Rust.coin_reveal_v2_fields_injective
#print axioms Ghost.CodeProofs.Rust.babybear_monty_mu_identity
#print axioms Ghost.CodeProofs.Rust.bb_from_u8_lt_prime
#print axioms Ghost.CodeProofs.Rust.monty_round_trip
#print axioms Ghost.CodeProofs.Rust.public_field_canonical_round_trip
#print axioms Ghost.CodeProofs.Rust.shipped_budgets_valid
#print axioms Ghost.CodeProofs.Rust.budget_enter_rejects_at_max
#print axioms Ghost.CodeProofs.Rust.budget_enter_no_overflow
#print axioms Ghost.CodeProofs.Rust.budget_leave_safe
#print axioms Ghost.CodeProofs.Rust.budget_charge_seq_rejects_excess
#print axioms Ghost.CodeProofs.Rust.budget_charge_seq_safe
#print axioms Ghost.CodeProofs.Rust.budget_charge_elem_rejects_excess
#print axioms Ghost.CodeProofs.Rust.budget_charge_elem_safe
#print axioms Ghost.CodeProofs.Rust.guard_seq_size_hint_bounded
#print axioms Ghost.CodeProofs.Rust.budget_trace_safety
#print axioms Ghost.CodeProofs.Rust.header_params_valid
#print axioms Ghost.CodeProofs.Rust.rust_header_guard_iff
