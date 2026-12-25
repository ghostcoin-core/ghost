/- Full-height trace soundness theorems for the remaining 6 Ghost statements:
   `CoinRevealV1`, `DataReveal`/`DataRevoke`, `DataHold` (with 40-level ordered marker-set
   non-membership + shared marker derivation), `PolicyReveal` (with zero remainder +
   5 public rule fields), `KnowAction`, and `KnowPreimage`. -/
import FullStatements

namespace Ghost.Circuits

-- =============================================================================
-- 1. CoinRevealV1 (`SaltedCoinReveal`, 2,048 rows, 43 perms, 415-byte binding)
-- =============================================================================

def coinV1_fpInSrcs : List ByteSrc :=
  expandRun (.constRun tagCoinFingerprintV2) ++
  (expandRun (.freeRun 32) ++
  (expandRun (.carriedRun 0 80) ++
  (expandRun (.constRun (coinV2Tag ++ emptyRuleBytes)) ++
   expandRun (.publicRun 227 32))))

def coinV1_commitSrcs : List ByteSrc := coinV2_commitInSrcs

def coinV1_markerSrcs : List ByteSrc := coinV2_markerSrcs

def coinV1_fpRemSrcs : List ByteSrc :=
  expandRun (.constRun tagCoinFingerprintV2) ++
  (expandRun (.freeRun 112) ++
  (expandRun (.constRun (coinV2Tag ++ emptyRuleBytes)) ++
   expandRun (.publicRun 227 32)))

def coinV1_bindingSrcs : List ByteSrc :=
  expandRun (.constRun tagCoinRevealBinding) ++ expandRun (.publicRun 0 415)

theorem coinV1_fpIn_checked : checkHashSpec coinRevealV1Spec 0 coinV1_fpInSrcs = true := by decide
theorem coinV1_commitIn_checked : checkHashSpec coinRevealV1Spec 2 coinV1_commitSrcs = true := by decide
theorem coinV1_merkle_checked : checkMerkleSpec coinRevealV1Spec 3 32 tagCoinTreeNode = true := by decide
theorem coinV1_marker_checked : checkHashSpec coinRevealV1Spec 35 coinV1_markerSrcs = true := by decide
theorem coinV1_fpRem_checked : checkHashSpec coinRevealV1Spec 36 coinV1_fpRemSrcs = true := by decide
theorem coinV1_commitRem_checked : checkHashSpec coinRevealV1Spec 38 coinV1_commitSrcs = true := by decide
theorem coinV1_binding_checked : checkHashSpec coinRevealV1Spec 39 coinV1_bindingSrcs = true := by decide

private theorem coinV1_pubConsts_check :
    coinRevealV1Spec.publicConsts.contains (42, stmtCoinReveal) = true ∧
    coinRevealV1Spec.publicConsts.contains (43, stmtVersion1) = true ∧
    coinRevealV1Spec.publicConsts.contains (44, 2) = true ∧
    coinRevealV1Spec.publicConsts.contains (45, 1) = true ∧
    coinRevealV1Spec.publicConsts.contains (46, purposeSpend) = true ∧
    (∀ i < 20, coinRevealV1Spec.publicConsts.contains (163 + i, 0) = true) ∧
    (∀ i < 20, coinRevealV1Spec.publicConsts.contains (195 + i, 0) = true) ∧
    (∀ i < 32, coinRevealV1Spec.publicConsts.contains (227 + i, 0) = true) := by
  decide

private theorem coinV1_limbTies_check :
    (∀ j < 6, (coinRevealV1Spec.perms[2]'(by decide)).limbTies.contains ⟨80 + j, 89 - 2 * j, 90 - 2 * j⟩ = true) ∧
    (∀ j < 6, (coinRevealV1Spec.perms[38]'(by decide)).limbTies.contains ⟨86 + j, 89 - 2 * j, 90 - 2 * j⟩ = true) := by
  decide

structure CoinRevealV1Witness where
  u : Nat → Nat
  r : Nat → Nat
  b : Nat → Nat
  salt : Nat → Nat
  vWord : Nat → Nat
  pos : Nat
  sibs : Nat → Digest32
  u' : Nat → Nat
  r' : Nat → Nat
  b' : Nat → Nat
  salt' : Nat → Nat
  remWord : Nat → Nat

def decodeCoinRevealV1 (t : Trace) : CoinRevealV1Witness where
  u := readTraceSlice t 0 26
  r := fun i => t 0 (carryBase + i)
  b := fun i => t 0 (carryBase + 32 + i)
  salt := fun i => t 0 (carryBase + 64 + i)
  vWord := amountWordFromPerm t 2
  pos := extractMerklePos t 3 32
  sibs := extractMerkleSib t 3 25
  u' := readTraceSlice t 36 26
  r' := readTraceSlice t 36 58
  b' := readTraceSlice t 36 90
  salt' := readTraceSlice t 36 122
  remWord := amountWordFromPerm t 38

theorem coinRevealV1_sound
    {t : Trace} {fields : Fin 415 → Nat} {digest : Fin 32 → Nat}
    (h : FullTraceSat coinRevealV1Spec t (appendPublic fields digest)) :
    let w := decodeCoinRevealV1 t
    let pv := appendPublic fields digest
    let outWord := fun i => pv (163 + i)
    let feeWord := fun i => pv (195 + i)
    let zeroRule : Nat → Nat := fun _ => 0
    let inFp := keccak256 (coinFingerprintInput w.u w.r w.b w.salt zeroRule)
    let inCommit := keccak256 (coinCommitmentInput inFp w.vWord)
    let remFp := keccak256 (coinFingerprintInput w.u' w.r' w.b' w.salt' zeroRule)
    let remCommit := keccak256 (coinCommitmentInput remFp w.remWord)
    -- Input opening & 32-level Merkle path
    (validAmountWord w.vWord ∧ amount96 w.vWord < 2 ^ 96 ∧
      w.pos < 2 ^ 32 ∧
      ∀ (i : Nat) (hi : i < 32), fields ⟨47 + i, by omega⟩ = merkleRoot tagCoinTreeNode inCommit w.pos w.sibs 32 i) ∧
    -- Public marker
    (∀ (i : Nat) (hi : i < 32), fields ⟨79 + i, by omega⟩ = keccak256 (coinMarkerInput w.r w.b w.salt) i) ∧
    -- Remainder opening & 96-bit conservation
    (validAmountWord w.remWord ∧ amount96 w.remWord < 2 ^ 96 ∧
      (∀ (i : Nat) (hi : i < 32), fields ⟨111 + i, by omega⟩ = remCommit i) ∧
      amount96 outWord < 2 ^ 96 ∧ amount96 feeWord < 2 ^ 96 ∧
      amount96 w.vWord = amount96 outWord + amount96 w.remWord + amount96 feeWord) ∧
    -- Empty public rule, fixed discriminators, and 415-byte binding digest
    (fields ⟨42, by decide⟩ = stmtCoinReveal ∧
      fields ⟨43, by decide⟩ = stmtVersion1 ∧
      fields ⟨44, by decide⟩ = 2 ∧
      fields ⟨45, by decide⟩ = 1 ∧
      fields ⟨46, by decide⟩ = purposeSpend ∧
      (∀ (i : Nat) (hi : i < 32), fields ⟨227 + i, by omega⟩ = 0) ∧
      ∀ (i : Nat) (hi : i < 32), digest ⟨i, hi⟩ = keccak256 (bindingInput tagCoinRevealBinding (extendFin fields) 415) i) := by
  let w := decodeCoinRevealV1 t
  let pv := appendPublic fields digest
  let zeroRule : Nat → Nat := fun _ => 0
  have hrule_z : ∀ i < 32, pv (227 + i) = 0 := fun i hi =>
    publicConst_of_mem h (coinV1_pubConsts_check.2.2.2.2.2.2.2 i hi)
  have hrule_eq : bytesList (fun k => pv (227 + k)) 32 = bytesList zeroRule 32 :=
    bytesList_congr hrule_z
  -- Input fingerprint F (perms 0..1)
  have hfp_sl_rbs : SliceAt coinV1_fpInSrcs 58 (expandRun (.carriedRun 0 80)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))
      (by simp [expandRun_length_const, expandRun_length_free, tagCoinFingerprintV2])
  have hfp_sl_mid : SliceAt coinV1_fpInSrcs 138 (expandRun (.constRun (coinV2Tag ++ emptyRuleBytes))) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_head _ _))))
      (by simp [expandRun_length_const, expandRun_length_free, expandRun_length_carried, tagCoinFingerprintV2])
  have hfp_sl_pub : SliceAt coinV1_fpInSrcs 172 (expandRun (.publicRun 227 32)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))))
      (by simp [expandRun_length_const, expandRun_length_free, expandRun_length_carried,
                tagCoinFingerprintV2, coinV2Tag, emptyRuleBytes])
  have hfpIn_msg : MsgBytesAgree t 0 0 (coinFingerprintInput w.u w.r w.b w.salt zeroRule) := by
    unfold coinFingerprintInput
    have h1 := MsgBytesAgree_constSlice h coinV1_fpIn_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_free t 0 26 32
    have h3 : MsgBytesAgree t 0 58 (bytesList w.r 32 ++ bytesList w.b 32 ++ bytesList w.salt 16) := by
      have hc := (MsgBytesAgree_carriedSlice h coinV1_fpIn_checked (by decide) hfp_sl_rbs).2
      rwa [← rbs_bytesList t] at hc
    have h4 := MsgBytesAgree_constSlice h coinV1_fpIn_checked hfp_sl_mid
    have h5 := MsgBytesAgree_pubSlice h coinV1_fpIn_checked hfp_sl_pub
    rw [hrule_eq] at h5
    have hall := MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3) h4) h5
    simpa only [List.append_assoc, List.length_append, bytesList_length] using hall
  have hfpIn_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 1)) i =
      keccak256 (coinFingerprintInput w.u w.r w.b w.salt zeroRule) i := by
    have hh := (hash_from_spec h coinV1_fpIn_checked
      (by simp [coinFingerprintInput, bytesList, coinV1_fpInSrcs, expandRun, tagCoinFingerprintV2, coinV2Tag, emptyRuleBytes]) hfpIn_msg).1
    have hlen : numPadBlocks (coinFingerprintInput w.u w.r w.b w.salt zeroRule).length = 2 := by
      simp [coinFingerprintInput, bytesList, tagCoinFingerprintV2, coinV2Tag, emptyRuleBytes, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  -- Input commitment C (perm 2)
  let inFp := keccak256 (coinFingerprintInput w.u w.r w.b w.salt zeroRule)
  have hc_sl_z20 : SliceAt coinV1_commitSrcs 59 (expandRun (.zeroRun 20)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))
      (by simp [expandRun_length_const, expandRun_length_prev, tagCoinCommitment, coinV2Tag])
  have hcommitIn_msg : MsgBytesAgree t 2 0 (coinCommitmentInput inFp w.vWord) := by
    unfold coinCommitmentInput
    have h1 := MsgBytesAgree_constSlice h coinV1_commitIn_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_prev h (start := 2) (off := 27) (by decide) (by decide) (by decide) rfl hfpIn_hash
    have h3 := MsgBytesAgree_zeroSlice h coinV1_commitIn_checked hc_sl_z20
    have h4 := MsgBytesAgree_free t 2 79 12
    have hall := MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3) h4
    rw [show bytesList w.vWord 32 = List.replicate 20 0 ++ bytesList (readTraceSlice t 2 79) 12 from
      amountWordFromPerm_bytesList t 2]
    simpa only [List.append_assoc, List.length_append, bytesList_length, List.length_replicate] using hall
  have hcommitIn_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 2)) i =
      keccak256 (coinCommitmentInput inFp w.vWord) i := by
    have hh := (hash_from_spec h coinV1_commitIn_checked
      (by simp [coinCommitmentInput, bytesList, coinV1_commitSrcs, coinV2_commitInSrcs, expandRun, tagCoinCommitment, coinV2Tag]) hcommitIn_msg).1
    have hlen : numPadBlocks (coinCommitmentInput inFp w.vWord).length = 1 := by
      simp [coinCommitmentInput, bytesList, tagCoinCommitment, coinV2Tag, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  -- Merkle root (perms 3..34)
  let inCommit := keccak256 (coinCommitmentInput inFp w.vWord)
  have hmerkle := merkleChain_from_spec h coinV1_merkle_checked hcommitIn_hash
  have hroot_out := public_output_extract h (p := 34) (dst := 47) (by decide) (by decide) (by decide) rfl
  have hroot : ∀ (i : Nat) (hi : i < 32), fields ⟨47 + i, by omega⟩ = merkleRoot tagCoinTreeNode inCommit w.pos w.sibs 32 i := by
    intro i hi; rw [← appendPublic_left fields digest (k := 47 + i) (by omega), hroot_out i hi]; exact hmerkle i hi
  have hpos : w.pos < 2 ^ 32 := by
    dsimp only [w, decodeCoinRevealV1, extractMerklePos]
    exact packBits_lt (fun l hl => dirBit_le_one h.bitsDir
      (by unfold firstRow numRounds; dsimp [coinRevealV1Spec, coinRevealV1Geometry]; omega))
  -- Marker (perm 35)
  have hm_sl_rbs : SliceAt coinV1_markerSrcs 21 (expandRun (.carriedRun 0 80)) :=
    SliceAt_at (SliceAt_skip (SliceAt_head _ _))
      (by simp [expandRun_length_const, tagCoinMarkerV2])
  have hmarker_msg : MsgBytesAgree t 35 0 (coinMarkerInput w.r w.b w.salt) := by
    unfold coinMarkerInput
    have h1 := MsgBytesAgree_constSlice h coinV1_marker_checked (SliceAt_head _ _)
    have h2 : MsgBytesAgree t 35 21 (bytesList w.r 32 ++ bytesList w.b 32 ++ bytesList w.salt 16) := by
      have hc := (MsgBytesAgree_carriedSlice h coinV1_marker_checked (by decide) hm_sl_rbs).2
      rwa [← rbs_bytesList t] at hc
    simpa only [List.append_assoc, List.length_append, bytesList_length] using MsgBytesAgree_append h1 h2
  have hmarker_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 35)) i =
      keccak256 (coinMarkerInput w.r w.b w.salt) i := by
    have hh := (hash_from_spec h coinV1_marker_checked
      (by simp [coinMarkerInput, bytesList, coinV1_markerSrcs, coinV2_markerSrcs, expandRun, tagCoinMarkerV2]) hmarker_msg).1
    have hlen : numPadBlocks (coinMarkerInput w.r w.b w.salt).length = 1 := by
      simp [coinMarkerInput, bytesList, tagCoinMarkerV2, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  have hmarker_out := public_output_extract h (p := 35) (dst := 79) (by decide) (by decide) (by decide) rfl
  have hmarker : ∀ (i : Nat) (hi : i < 32), fields ⟨79 + i, by omega⟩ = keccak256 (coinMarkerInput w.r w.b w.salt) i := by
    intro i hi; rw [← appendPublic_left fields digest (k := 79 + i) (by omega), hmarker_out i hi]; exact hmarker_hash i hi
  -- Remainder F' (perms 36..37) & C' (perm 38)
  have hfpR_sl_mid : SliceAt coinV1_fpRemSrcs 138 (expandRun (.constRun (coinV2Tag ++ emptyRuleBytes))) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))
      (by simp [expandRun_length_const, expandRun_length_free, tagCoinFingerprintV2])
  have hfpR_sl_pub : SliceAt coinV1_fpRemSrcs 172 (expandRun (.publicRun 227 32)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_head _ _))))
      (by simp [expandRun_length_const, expandRun_length_free, tagCoinFingerprintV2, coinV2Tag, emptyRuleBytes])
  have hfpRem_msg : MsgBytesAgree t 36 0 (coinFingerprintInput w.u' w.r' w.b' w.salt' zeroRule) := by
    unfold coinFingerprintInput
    have h1 := MsgBytesAgree_constSlice h coinV1_fpRem_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_free t 36 26 32
    have h3 := MsgBytesAgree_free t 36 58 32
    have h4 := MsgBytesAgree_free t 36 90 32
    have h5 := MsgBytesAgree_free t 36 122 16
    have h6 := MsgBytesAgree_constSlice h coinV1_fpRem_checked hfpR_sl_mid
    have h7 := MsgBytesAgree_pubSlice h coinV1_fpRem_checked hfpR_sl_pub
    rw [hrule_eq] at h7
    have hall := MsgBytesAgree_append
      (MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append
        (MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3) h4) h5) h6) h7
    simpa only [List.append_assoc, List.length_append, bytesList_length] using hall
  have hfpRem_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 37)) i =
      keccak256 (coinFingerprintInput w.u' w.r' w.b' w.salt' zeroRule) i := by
    have hh := (hash_from_spec h coinV1_fpRem_checked
      (by simp [coinFingerprintInput, bytesList, coinV1_fpRemSrcs, expandRun, tagCoinFingerprintV2, coinV2Tag, emptyRuleBytes]) hfpRem_msg).1
    have hlen : numPadBlocks (coinFingerprintInput w.u' w.r' w.b' w.salt' zeroRule).length = 2 := by
      simp [coinFingerprintInput, bytesList, tagCoinFingerprintV2, coinV2Tag, emptyRuleBytes, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  let remFp := keccak256 (coinFingerprintInput w.u' w.r' w.b' w.salt' zeroRule)
  have hcommitRem_msg : MsgBytesAgree t 38 0 (coinCommitmentInput remFp w.remWord) := by
    unfold coinCommitmentInput
    have h1 := MsgBytesAgree_constSlice h coinV1_commitRem_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_prev h (start := 38) (off := 27) (by decide) (by decide) (by decide) rfl hfpRem_hash
    have h3 := MsgBytesAgree_zeroSlice h coinV1_commitRem_checked hc_sl_z20
    have h4 := MsgBytesAgree_free t 38 79 12
    have hall := MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3) h4
    rw [show bytesList w.remWord 32 = List.replicate 20 0 ++ bytesList (readTraceSlice t 38 79) 12 from
      amountWordFromPerm_bytesList t 38]
    simpa only [List.append_assoc, List.length_append, bytesList_length, List.length_replicate] using hall
  have hcommitRem_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 38)) i =
      keccak256 (coinCommitmentInput remFp w.remWord) i := by
    have hh := (hash_from_spec h coinV1_commitRem_checked
      (by simp [coinCommitmentInput, bytesList, coinV1_commitSrcs, coinV2_commitInSrcs, expandRun, tagCoinCommitment, coinV2Tag]) hcommitRem_msg).1
    have hlen : numPadBlocks (coinCommitmentInput remFp w.remWord).length = 1 := by
      simp [coinCommitmentInput, bytesList, tagCoinCommitment, coinV2Tag, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  have hrem_out := public_output_extract h (p := 38) (dst := 111) (by decide) (by decide) (by decide) rfl
  have hrem : ∀ (i : Nat) (hi : i < 32), fields ⟨111 + i, by omega⟩ = keccak256 (coinCommitmentInput remFp w.remWord) i := by
    intro i hi; rw [← appendPublic_left fields digest (k := 111 + i) (by omega), hrem_out i hi]; exact hcommitRem_hash i hi
  -- Conservation
  have hv_valid := amountWordFromPerm_valid h (p := 2) (by decide)
  have hrem_valid := amountWordFromPerm_valid h (p := 38) (by decide)
  have hv_ties := amountWordFromPerm_limb_eq h (p := 2) (cBase := 80) (by decide) (by decide) (by decide) coinV1_limbTies_check.1
  have hrem_ties := amountWordFromPerm_limb_eq h (p := 38) (cBase := 86) (by decide) (by decide) (by decide) coinV1_limbTies_check.2
  have hout_z : ∀ i < 20, pv (163 + i) = 0 := fun i hi => publicConst_of_mem h (coinV1_pubConsts_check.2.2.2.2.2.1 i hi)
  have hfee_z : ∀ i < 20, pv (195 + i) = 0 := fun i hi => publicConst_of_mem h (coinV1_pubConsts_check.2.2.2.2.2.2.1 i hi)
  obtain ⟨hv_lt, hout_lt, hrem_lt, hfee_lt, hcons_eq⟩ :=
    conservation_extract h (cons := ⟨80, 86, 92, 163, 195⟩) rfl (by decide) (by decide)
      hv_valid hrem_valid hout_z hfee_z (by decide) (by decide) hv_ties hrem_ties
  -- Binding (perms 39..42)
  have hbind_sl_pub : SliceAt coinV1_bindingSrcs 29 (expandRun (.publicRun 0 415)) :=
    SliceAt_at (SliceAt_skip (SliceAt_head _ _))
      (by simp [expandRun_length_const, tagCoinRevealBinding])
  have hbind_msg : MsgBytesAgree t 39 0 (bindingInput tagCoinRevealBinding (extendFin fields) 415) := by
    unfold bindingInput
    have h1 := MsgBytesAgree_constSlice h coinV1_binding_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_pubSlice h coinV1_binding_checked hbind_sl_pub
    have h2' : MsgBytesAgree t 39 29 (bytesList (extendFin fields) 415) := by
      rwa [show bytesList (fun k => appendPublic fields digest (0 + k)) 415 = bytesList (extendFin fields) 415 from
        bytesList_congr (fun k hk => by rw [Nat.zero_add]; exact appendPublic_extendFin fields digest hk)] at h2
    simpa only [List.length_append, bytesList_length] using MsgBytesAgree_append h1 h2'
  have hbind_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 42)) i =
      keccak256 (bindingInput tagCoinRevealBinding (extendFin fields) 415) i := by
    have hh := (hash_from_spec h coinV1_binding_checked
      (by simp [bindingInput, bytesList, coinV1_bindingSrcs, expandRun, tagCoinRevealBinding]) hbind_msg).1
    have hlen : numPadBlocks (bindingInput tagCoinRevealBinding (extendFin fields) 415).length = 4 := by
      simp [bindingInput, bytesList, tagCoinRevealBinding, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  have hbind_out := public_output_extract h (p := 42) (dst := 415) (by decide) (by decide) (by decide) rfl
  have hbind : ∀ (i : Nat) (hi : i < 32), digest ⟨i, hi⟩ =
      keccak256 (bindingInput tagCoinRevealBinding (extendFin fields) 415) i := by
    intro i hi; rw [← appendPublic_right fields digest hi, hbind_out i hi]; exact hbind_hash i hi
  refine ⟨⟨hv_valid, hv_lt, hpos, hroot⟩, hmarker,
          ⟨hrem_valid, hrem_lt, hrem, hout_lt, hfee_lt, hcons_eq⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, hbind⟩⟩
  · rw [← appendPublic_left fields digest (k := 42) (by decide)]; exact publicConst_of_mem h coinV1_pubConsts_check.1
  · rw [← appendPublic_left fields digest (k := 43) (by decide)]; exact publicConst_of_mem h coinV1_pubConsts_check.2.1
  · rw [← appendPublic_left fields digest (k := 44) (by decide)]; exact publicConst_of_mem h coinV1_pubConsts_check.2.2.1
  · rw [← appendPublic_left fields digest (k := 45) (by decide)]; exact publicConst_of_mem h coinV1_pubConsts_check.2.2.2.1
  · rw [← appendPublic_left fields digest (k := 46) (by decide)]; exact publicConst_of_mem h coinV1_pubConsts_check.2.2.2.2.1
  · intro i hi; rw [← appendPublic_left fields digest (k := 227 + i) (by omega)]; exact hrule_z i hi

-- =============================================================================
-- 2. DataReveal / DataRevoke (`SaltedDataReveal`, 1,024 rows, 38 perms, 239-byte binding)
-- =============================================================================

def dataRev_fpSrcs : List ByteSrc :=
  expandRun (.constRun tagDataFingerprintV2) ++
  (expandRun (.freeRun 32) ++
  (expandRun (.carriedRun 0 80) ++
  (expandRun (.constRun dataV2Tag) ++
  (expandRun (.publicRun 207 32) ++
   expandRun (.publicRun 175 32)))))

def dataRev_commitSrcs : List ByteSrc :=
  expandRun (.constRun (tagDataCommitment ++ dataV2Tag ++ dataReserveWord)) ++
  expandRun (.prevRun 0 32)

def dataRev_markerSrcs : List ByteSrc :=
  expandRun (.constRun tagDataMarkerV2) ++ expandRun (.carriedRun 0 80)

def dataRev_bindingSrcs : List ByteSrc :=
  expandRun (.constRun tagDataRevealBinding) ++ expandRun (.publicRun 0 239)

theorem dataRev_fp_checked : checkHashSpec dataRevealSpec 0 dataRev_fpSrcs = true := by decide
theorem dataRev_commit_checked : checkHashSpec dataRevealSpec 2 dataRev_commitSrcs = true := by decide
theorem dataRev_merkle_checked : checkMerkleSpec dataRevealSpec 3 32 tagDataTreeNode = true := by decide
theorem dataRev_marker_checked : checkHashSpec dataRevealSpec 35 dataRev_markerSrcs = true := by decide
theorem dataRev_binding_checked : checkHashSpec dataRevealSpec 36 dataRev_bindingSrcs = true := by decide

private theorem dataRev_pubConsts_check :
    dataRevealSpec.publicConsts.contains (42, stmtDataReveal) = true ∧
    dataRevealSpec.publicConsts.contains (43, stmtVersion1) = true ∧
    dataRevealSpec.publicConsts.contains (44, 2) = true ∧
    dataRevealSpec.publicConsts.contains (45, 2) = true ∧
    (∀ i < 32, dataRevealSpec.publicConsts.contains (175 + i, 0) = true) := by
  decide

structure DataRevealWitness where
  u : Nat → Nat
  r : Nat → Nat
  b : Nat → Nat
  salt : Nat → Nat
  pos : Nat
  sibs : Nat → Digest32

def decodeDataReveal (t : Trace) : DataRevealWitness where
  u := readTraceSlice t 0 26
  r := fun i => t 0 (carryBase + i)
  b := fun i => t 0 (carryBase + 32 + i)
  salt := fun i => t 0 (carryBase + 64 + i)
  pos := extractMerklePos t 3 32
  sibs := extractMerkleSib t 3 25

theorem dataReveal_sound
    {t : Trace} {fields : Fin 239 → Nat} {digest : Fin 32 → Nat}
    (h : FullTraceSat dataRevealSpec t (appendPublic fields digest)) :
    let w := decodeDataReveal t
    let cf := fun i => appendPublic fields digest (207 + i)
    let zeroRule : Nat → Nat := fun _ => 0
    let fp := keccak256 (dataFingerprintInput w.u w.r w.b w.salt cf zeroRule)
    let commit := keccak256 (dataCommitmentInput fp)
    -- Data opening & 32-level data Merkle path to public root
    (w.pos < 2 ^ 32 ∧
      (∀ i < 32, squeezeDigest (outLimb t (lastRow 2)) i = commit i) ∧
      ∀ (i : Nat) (hi : i < 32), fields ⟨47 + i, by omega⟩ = merkleRoot tagDataTreeNode commit w.pos w.sibs 32 i) ∧
    -- Public data marker bound to same (r, b, salt)
    (∀ (i : Nat) (hi : i < 32), fields ⟨79 + i, by omega⟩ = keccak256 (dataMarkerInput w.r w.b w.salt) i) ∧
    -- Empty rule, fixed discriminators, and 239-byte purpose-bound binding digest
    (fields ⟨42, by decide⟩ = stmtDataReveal ∧
      fields ⟨43, by decide⟩ = stmtVersion1 ∧
      fields ⟨44, by decide⟩ = 2 ∧
      fields ⟨45, by decide⟩ = 2 ∧
      (∀ (i : Nat) (hi : i < 32), fields ⟨175 + i, by omega⟩ = 0) ∧
      ∀ (i : Nat) (hi : i < 32), digest ⟨i, hi⟩ = keccak256 (bindingInput tagDataRevealBinding (extendFin fields) 239) i) := by
  let w := decodeDataReveal t
  let pv := appendPublic fields digest
  let cf := fun i => pv (207 + i)
  let zeroRule : Nat → Nat := fun _ => 0
  have hrule_z : ∀ i < 32, pv (175 + i) = 0 := fun i hi =>
    publicConst_of_mem h (dataRev_pubConsts_check.2.2.2.2 i hi)
  have hrule_eq : bytesList (fun k => pv (175 + k)) 32 = bytesList zeroRule 32 :=
    bytesList_congr hrule_z
  -- Fingerprint F (perms 0..1)
  have hfp_sl_rbs : SliceAt dataRev_fpSrcs 58 (expandRun (.carriedRun 0 80)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))
      (by simp [expandRun_length_const, expandRun_length_free, tagDataFingerprintV2])
  have hfp_sl_tag2 : SliceAt dataRev_fpSrcs 138 (expandRun (.constRun dataV2Tag)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_head _ _))))
      (by simp [expandRun_length_const, expandRun_length_free, expandRun_length_carried, tagDataFingerprintV2])
  have hfp_sl_cf : SliceAt dataRev_fpSrcs 140 (expandRun (.publicRun 207 32)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))))
      (by simp [expandRun_length_const, expandRun_length_free, expandRun_length_carried, tagDataFingerprintV2, dataV2Tag])
  have hfp_sl_rule : SliceAt dataRev_fpSrcs 172 (expandRun (.publicRun 175 32)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_head _ _))))))
      (by simp [expandRun_length_const, expandRun_length_free, expandRun_length_carried,
                expandRun_length_pub, tagDataFingerprintV2, dataV2Tag])
  have hfp_msg : MsgBytesAgree t 0 0 (dataFingerprintInput w.u w.r w.b w.salt cf zeroRule) := by
    unfold dataFingerprintInput
    have h1 := MsgBytesAgree_constSlice h dataRev_fp_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_free t 0 26 32
    have h3 : MsgBytesAgree t 0 58 (bytesList w.r 32 ++ bytesList w.b 32 ++ bytesList w.salt 16) := by
      have hc := (MsgBytesAgree_carriedSlice h dataRev_fp_checked (by decide) hfp_sl_rbs).2
      rwa [← rbs_bytesList t] at hc
    have h4 := MsgBytesAgree_constSlice h dataRev_fp_checked hfp_sl_tag2
    have h5 := MsgBytesAgree_pubSlice h dataRev_fp_checked hfp_sl_cf
    have h6 := MsgBytesAgree_pubSlice h dataRev_fp_checked hfp_sl_rule
    rw [hrule_eq] at h6
    have hall := MsgBytesAgree_append
      (MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3) h4) h5) h6
    simpa only [List.append_assoc, List.length_append, bytesList_length] using hall
  have hfp_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 1)) i =
      keccak256 (dataFingerprintInput w.u w.r w.b w.salt cf zeroRule) i := by
    have hh := (hash_from_spec h dataRev_fp_checked
      (by simp [dataFingerprintInput, bytesList, dataRev_fpSrcs, expandRun, tagDataFingerprintV2, dataV2Tag]) hfp_msg).1
    have hlen : numPadBlocks (dataFingerprintInput w.u w.r w.b w.salt cf zeroRule).length = 2 := by
      simp [dataFingerprintInput, bytesList, tagDataFingerprintV2, dataV2Tag, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  -- Data commitment C (perm 2)
  let fp := keccak256 (dataFingerprintInput w.u w.r w.b w.salt cf zeroRule)
  have hcommit_msg : MsgBytesAgree t 2 0 (dataCommitmentInput fp) := by
    unfold dataCommitmentInput
    have h1 := MsgBytesAgree_constSlice h dataRev_commit_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_prev h (start := 2) (off := 59) (by decide) (by decide) (by decide) rfl hfp_hash
    simpa only [List.append_assoc, List.length_append, bytesList_length] using MsgBytesAgree_append h1 h2
  have hcommit_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 2)) i =
      keccak256 (dataCommitmentInput fp) i := by
    have hh := (hash_from_spec h dataRev_commit_checked
      (by simp [dataCommitmentInput, bytesList, dataRev_commitSrcs, expandRun, tagDataCommitment, dataV2Tag, dataReserveWord]) hcommit_msg).1
    have hlen : numPadBlocks (dataCommitmentInput fp).length = 1 := by
      simp [dataCommitmentInput, bytesList, tagDataCommitment, dataV2Tag, dataReserveWord, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  -- 32-level data Merkle path (perms 3..34)
  let commit := keccak256 (dataCommitmentInput fp)
  have hmerkle := merkleChain_from_spec h dataRev_merkle_checked hcommit_hash
  have hroot_out := public_output_extract h (p := 34) (dst := 47) (by decide) (by decide) (by decide) rfl
  have hroot : ∀ (i : Nat) (hi : i < 32), fields ⟨47 + i, by omega⟩ = merkleRoot tagDataTreeNode commit w.pos w.sibs 32 i := by
    intro i hi; rw [← appendPublic_left fields digest (k := 47 + i) (by omega), hroot_out i hi]; exact hmerkle i hi
  have hpos : w.pos < 2 ^ 32 := by
    dsimp only [w, decodeDataReveal, extractMerklePos]
    exact packBits_lt (fun l hl => dirBit_le_one h.bitsDir
      (by unfold firstRow numRounds; dsimp [dataRevealSpec, dataRevealGeometry]; omega))
  -- Data marker (perm 35)
  have hm_sl_rbs : SliceAt dataRev_markerSrcs 21 (expandRun (.carriedRun 0 80)) :=
    SliceAt_at (SliceAt_skip (SliceAt_head _ _))
      (by simp [expandRun_length_const, tagDataMarkerV2])
  have hmarker_msg : MsgBytesAgree t 35 0 (dataMarkerInput w.r w.b w.salt) := by
    unfold dataMarkerInput
    have h1 := MsgBytesAgree_constSlice h dataRev_marker_checked (SliceAt_head _ _)
    have h2 : MsgBytesAgree t 35 21 (bytesList w.r 32 ++ bytesList w.b 32 ++ bytesList w.salt 16) := by
      have hc := (MsgBytesAgree_carriedSlice h dataRev_marker_checked (by decide) hm_sl_rbs).2
      rwa [← rbs_bytesList t] at hc
    simpa only [List.append_assoc, List.length_append, bytesList_length] using MsgBytesAgree_append h1 h2
  have hmarker_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 35)) i =
      keccak256 (dataMarkerInput w.r w.b w.salt) i := by
    have hh := (hash_from_spec h dataRev_marker_checked
      (by simp [dataMarkerInput, bytesList, dataRev_markerSrcs, expandRun, tagDataMarkerV2]) hmarker_msg).1
    have hlen : numPadBlocks (dataMarkerInput w.r w.b w.salt).length = 1 := by
      simp [dataMarkerInput, bytesList, tagDataMarkerV2, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  have hmarker_out := public_output_extract h (p := 35) (dst := 79) (by decide) (by decide) (by decide) rfl
  have hmarker : ∀ (i : Nat) (hi : i < 32), fields ⟨79 + i, by omega⟩ = keccak256 (dataMarkerInput w.r w.b w.salt) i := by
    intro i hi; rw [← appendPublic_left fields digest (k := 79 + i) (by omega), hmarker_out i hi]; exact hmarker_hash i hi
  -- Binding (perms 36..37)
  have hbind_sl_pub : SliceAt dataRev_bindingSrcs 29 (expandRun (.publicRun 0 239)) :=
    SliceAt_at (SliceAt_skip (SliceAt_head _ _))
      (by simp [expandRun_length_const, tagDataRevealBinding])
  have hbind_msg : MsgBytesAgree t 36 0 (bindingInput tagDataRevealBinding (extendFin fields) 239) := by
    unfold bindingInput
    have h1 := MsgBytesAgree_constSlice h dataRev_binding_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_pubSlice h dataRev_binding_checked hbind_sl_pub
    have h2' : MsgBytesAgree t 36 29 (bytesList (extendFin fields) 239) := by
      rwa [show bytesList (fun k => appendPublic fields digest (0 + k)) 239 = bytesList (extendFin fields) 239 from
        bytesList_congr (fun k hk => by rw [Nat.zero_add]; exact appendPublic_extendFin fields digest hk)] at h2
    simpa only [List.length_append, bytesList_length] using MsgBytesAgree_append h1 h2'
  have hbind_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 37)) i =
      keccak256 (bindingInput tagDataRevealBinding (extendFin fields) 239) i := by
    have hh := (hash_from_spec h dataRev_binding_checked
      (by simp [bindingInput, bytesList, dataRev_bindingSrcs, expandRun, tagDataRevealBinding]) hbind_msg).1
    have hlen : numPadBlocks (bindingInput tagDataRevealBinding (extendFin fields) 239).length = 2 := by
      simp [bindingInput, bytesList, tagDataRevealBinding, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  have hbind_out := public_output_extract h (p := 37) (dst := 239) (by decide) (by decide) (by decide) rfl
  have hbind : ∀ (i : Nat) (hi : i < 32), digest ⟨i, hi⟩ =
      keccak256 (bindingInput tagDataRevealBinding (extendFin fields) 239) i := by
    intro i hi; rw [← appendPublic_right fields digest hi, hbind_out i hi]; exact hbind_hash i hi
  refine ⟨⟨hpos, hcommit_hash, hroot⟩, hmarker, ⟨?_, ?_, ?_, ?_, ?_, hbind⟩⟩
  · rw [← appendPublic_left fields digest (k := 42) (by decide)]; exact publicConst_of_mem h dataRev_pubConsts_check.1
  · rw [← appendPublic_left fields digest (k := 43) (by decide)]; exact publicConst_of_mem h dataRev_pubConsts_check.2.1
  · rw [← appendPublic_left fields digest (k := 44) (by decide)]; exact publicConst_of_mem h dataRev_pubConsts_check.2.2.1
  · rw [← appendPublic_left fields digest (k := 45) (by decide)]; exact publicConst_of_mem h dataRev_pubConsts_check.2.2.2.1
  · intro i hi; rw [← appendPublic_left fields digest (k := 175 + i) (by omega)]; exact hrule_z i hi

-- =============================================================================
-- 3. DataHold (`SaltedHold`, 2,048 rows, 79 perms, 40-level marker-set non-membership)
-- =============================================================================

def dataHold_fpSrcs : List ByteSrc :=
  expandRun (.constRun tagDataFingerprintV2) ++
  (expandRun (.freeRun 32) ++
  (expandRun (.carriedRun 0 80) ++
  (expandRun (.constRun dataV2Tag) ++
  (expandRun (.publicRun 175 32) ++
   expandRun (.freeRun 32)))))

def dataHold_commitSrcs : List ByteSrc := dataRev_commitSrcs
def dataHold_markerSrcs : List ByteSrc := dataRev_markerSrcs

def dataHold_msLeafSrcs : List ByteSrc :=
  expandRun (.constRun tagDataMarkerSetLeaf) ++ expandRun (.freeRun 69)

def dataHold_bindingSrcs : List ByteSrc :=
  expandRun (.constRun tagHoldBinding) ++ expandRun (.publicRun 0 207)

theorem dataHold_fp_checked : checkHashSpec dataHoldSpec 0 dataHold_fpSrcs = true := by decide
theorem dataHold_commit_checked : checkHashSpec dataHoldSpec 2 dataHold_commitSrcs = true := by decide
theorem dataHold_merkle_checked : checkMerkleSpec dataHoldSpec 3 32 tagDataTreeNode = true := by decide
theorem dataHold_marker_checked : checkHashSpec dataHoldSpec 35 dataHold_markerSrcs = true := by decide
theorem dataHold_msLeaf_checked : checkHashSpec dataHoldSpec 36 dataHold_msLeafSrcs = true := by decide
theorem dataHold_msMerkle_checked : checkMerkleSpec dataHoldSpec 37 40 tagDataMarkerSetNode = true := by decide
theorem dataHold_binding_checked : checkHashSpec dataHoldSpec 77 dataHold_bindingSrcs = true := by decide

private theorem dataHold_pubConsts_check :
    dataHoldSpec.publicConsts.contains (42, stmtHold) = true ∧
    dataHoldSpec.publicConsts.contains (43, stmtVersion1) = true ∧
    dataHoldSpec.publicConsts.contains (44, 2) = true ∧
    dataHoldSpec.publicConsts.contains (45, 2) = true ∧
    dataHoldSpec.publicConsts.contains (46, purposeHold) = true := by
  decide

structure DataHoldWitness where
  u : Nat → Nat
  r : Nat → Nat
  b : Nat → Nat
  salt : Nat → Nat
  rule : Nat → Nat
  dataPos : Nat
  dataSibs : Nat → Digest32
  low : Nat → Nat
  next : Nat → Nat
  nextIdx : Nat → Nat
  msPos : Nat
  msSibs : Nat → Digest32

def decodeDataHold (t : Trace) : DataHoldWitness where
  u := readTraceSlice t 0 26
  r := fun i => t 0 (carryBase + i)
  b := fun i => t 0 (carryBase + 32 + i)
  salt := fun i => t 0 (carryBase + 64 + i)
  rule := readTraceSlice t 0 172
  dataPos := extractMerklePos t 3 32
  dataSibs := extractMerkleSib t 3 25
  low := readTraceSlice t 36 30
  next := readTraceSlice t 36 62
  nextIdx := readTraceSlice t 36 94
  msPos := extractMerklePos t 37 40
  msSibs := extractMerkleSib t 37 31

theorem dataHold_sound
    {t : Trace} {fields : Fin 207 → Nat} {digest : Fin 32 → Nat}
    (h : FullTraceSat dataHoldSpec t (appendPublic fields digest)) :
    let w := decodeDataHold t
    let cf := fun i => appendPublic fields digest (175 + i)
    let fp := keccak256 (dataFingerprintInput w.u w.r w.b w.salt cf w.rule)
    let commit := keccak256 (dataCommitmentInput fp)
    let marker := keccak256 (dataMarkerInput w.r w.b w.salt)
    let msLeaf := keccak256 (markerSetLeafInput w.low w.next w.nextIdx)
    -- Data opening & 32-level data Merkle path to public root
    (w.dataPos < 2 ^ 32 ∧
      ∀ (i : Nat) (hi : i < 32), fields ⟨47 + i, by omega⟩ = merkleRoot tagDataTreeNode commit w.dataPos w.dataSibs 32 i) ∧
    -- Private data marker & strict gap ordering (`low < marker ∧ (marker < next ∨ next = 0)`)
    ((∀ i < 32, squeezeDigest (outLimb t (lastRow 35)) i = marker i) ∧
      readBE w.low 32 < readBE marker 32 ∧
      (readBE marker 32 < readBE w.next 32 ∨ ∀ i < 32, w.next i = 0)) ∧
    -- 40-level marker-set Merkle path authenticating `(low, next, nextIdx)` to `marker_set_root`
    (w.msPos < 2 ^ 40 ∧
      ∀ (i : Nat) (hi : i < 32), fields ⟨79 + i, by omega⟩ = merkleRoot tagDataMarkerSetNode msLeaf w.msPos w.msSibs 40 i) ∧
    -- Fixed discriminators & 207-byte binding digest
    (fields ⟨42, by decide⟩ = stmtHold ∧
      fields ⟨43, by decide⟩ = stmtVersion1 ∧
      fields ⟨44, by decide⟩ = 2 ∧
      fields ⟨45, by decide⟩ = 2 ∧
      fields ⟨46, by decide⟩ = purposeHold ∧
      ∀ (i : Nat) (hi : i < 32), digest ⟨i, hi⟩ = keccak256 (bindingInput tagHoldBinding (extendFin fields) 207) i) := by
  let w := decodeDataHold t
  let pv := appendPublic fields digest
  let cf := fun i => pv (175 + i)
  -- Fingerprint F (perms 0..1)
  have hfp_sl_rbs : SliceAt dataHold_fpSrcs 58 (expandRun (.carriedRun 0 80)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))
      (by simp [expandRun_length_const, expandRun_length_free, tagDataFingerprintV2])
  have hfp_sl_tag2 : SliceAt dataHold_fpSrcs 138 (expandRun (.constRun dataV2Tag)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_head _ _))))
      (by simp [expandRun_length_const, expandRun_length_free, expandRun_length_carried, tagDataFingerprintV2])
  have hfp_sl_cf : SliceAt dataHold_fpSrcs 140 (expandRun (.publicRun 175 32)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))))
      (by simp [expandRun_length_const, expandRun_length_free, expandRun_length_carried, tagDataFingerprintV2, dataV2Tag])
  have hfp_msg : MsgBytesAgree t 0 0 (dataFingerprintInput w.u w.r w.b w.salt cf w.rule) := by
    unfold dataFingerprintInput
    have h1 := MsgBytesAgree_constSlice h dataHold_fp_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_free t 0 26 32
    have h3 : MsgBytesAgree t 0 58 (bytesList w.r 32 ++ bytesList w.b 32 ++ bytesList w.salt 16) := by
      have hc := (MsgBytesAgree_carriedSlice h dataHold_fp_checked (by decide) hfp_sl_rbs).2
      rwa [← rbs_bytesList t] at hc
    have h4 := MsgBytesAgree_constSlice h dataHold_fp_checked hfp_sl_tag2
    have h5 := MsgBytesAgree_pubSlice h dataHold_fp_checked hfp_sl_cf
    have h6 := MsgBytesAgree_free t 0 172 32
    have hall := MsgBytesAgree_append
      (MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3) h4) h5) h6
    simpa only [List.append_assoc, List.length_append, bytesList_length] using hall
  have hfp_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 1)) i =
      keccak256 (dataFingerprintInput w.u w.r w.b w.salt cf w.rule) i := by
    have hh := (hash_from_spec h dataHold_fp_checked
      (by simp [dataFingerprintInput, bytesList, dataHold_fpSrcs, expandRun, tagDataFingerprintV2, dataV2Tag]) hfp_msg).1
    have hlen : numPadBlocks (dataFingerprintInput w.u w.r w.b w.salt cf w.rule).length = 2 := by
      simp [dataFingerprintInput, bytesList, tagDataFingerprintV2, dataV2Tag, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  -- Data commitment C (perm 2)
  let fp := keccak256 (dataFingerprintInput w.u w.r w.b w.salt cf w.rule)
  have hcommit_msg : MsgBytesAgree t 2 0 (dataCommitmentInput fp) := by
    unfold dataCommitmentInput
    have h1 := MsgBytesAgree_constSlice h dataHold_commit_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_prev h (start := 2) (off := 59) (by decide) (by decide) (by decide) rfl hfp_hash
    simpa only [List.append_assoc, List.length_append, bytesList_length] using MsgBytesAgree_append h1 h2
  have hcommit_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 2)) i =
      keccak256 (dataCommitmentInput fp) i := by
    have hh := (hash_from_spec h dataHold_commit_checked
      (by simp [dataCommitmentInput, bytesList, dataHold_commitSrcs, dataRev_commitSrcs, expandRun, tagDataCommitment, dataV2Tag, dataReserveWord]) hcommit_msg).1
    have hlen : numPadBlocks (dataCommitmentInput fp).length = 1 := by
      simp [dataCommitmentInput, bytesList, tagDataCommitment, dataV2Tag, dataReserveWord, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  -- 32-level data Merkle path (perms 3..34)
  let commit := keccak256 (dataCommitmentInput fp)
  have hmerkle := merkleChain_from_spec h dataHold_merkle_checked hcommit_hash
  have hroot_out := public_output_extract h (p := 34) (dst := 47) (by decide) (by decide) (by decide) rfl
  have hroot : ∀ (i : Nat) (hi : i < 32), fields ⟨47 + i, by omega⟩ = merkleRoot tagDataTreeNode commit w.dataPos w.dataSibs 32 i := by
    intro i hi; rw [← appendPublic_left fields digest (k := 47 + i) (by omega), hroot_out i hi]; exact hmerkle i hi
  have hdpos : w.dataPos < 2 ^ 32 := by
    dsimp only [w, decodeDataHold, extractMerklePos]
    exact packBits_lt (fun l hl => dirBit_le_one h.bitsDir
      (by unfold firstRow numRounds; dsimp [dataHoldSpec, dataHoldGeometry]; omega))
  -- Private data marker (perm 35)
  have hm_sl_rbs : SliceAt dataHold_markerSrcs 21 (expandRun (.carriedRun 0 80)) :=
    SliceAt_at (SliceAt_skip (SliceAt_head _ _))
      (by simp [expandRun_length_const, tagDataMarkerV2])
  have hmarker_msg : MsgBytesAgree t 35 0 (dataMarkerInput w.r w.b w.salt) := by
    unfold dataMarkerInput
    have h1 := MsgBytesAgree_constSlice h dataHold_marker_checked (SliceAt_head _ _)
    have h2 : MsgBytesAgree t 35 21 (bytesList w.r 32 ++ bytesList w.b 32 ++ bytesList w.salt 16) := by
      have hc := (MsgBytesAgree_carriedSlice h dataHold_marker_checked (by decide) hm_sl_rbs).2
      rwa [← rbs_bytesList t] at hc
    simpa only [List.append_assoc, List.length_append, bytesList_length] using MsgBytesAgree_append h1 h2
  have hmarker_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 35)) i =
      keccak256 (dataMarkerInput w.r w.b w.salt) i := by
    have hh := (hash_from_spec h dataHold_marker_checked
      (by simp [dataMarkerInput, bytesList, dataHold_markerSrcs, dataRev_markerSrcs, expandRun, tagDataMarkerV2]) hmarker_msg).1
    have hlen : numPadBlocks (dataMarkerInput w.r w.b w.salt).length = 1 := by
      simp [dataMarkerInput, bytesList, tagDataMarkerV2, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  -- Strict ordering extraction (`low < marker ∧ (marker < next ∨ next = 0)`)
  have hord := ordering_extract h (ord := ⟨34, 35, 30, 62⟩) rfl (by decide) (by decide) (by decide)
  have hlow_eq : ∀ i < 32, blockByte t (firstRow 36) (30 + i) = w.low i := by
    intro i hi
    dsimp only [w, decodeDataHold, readTraceSlice]
    have hlt : 30 + i < rateBytes := by unfold rateBytes; omega
    rw [Nat.div_eq_of_lt hlt, Nat.add_zero, Nat.mod_eq_of_lt hlt]
  have hnext_eq : ∀ i < 32, blockByte t (firstRow 36) (62 + i) = w.next i := by
    intro i hi
    dsimp only [w, decodeDataHold, readTraceSlice]
    have hlt : 62 + i < rateBytes := by unfold rateBytes; omega
    rw [Nat.div_eq_of_lt hlt, Nat.add_zero, Nat.mod_eq_of_lt hlt]
  have hord_low : readBE w.low 32 < readBE (keccak256 (dataMarkerInput w.r w.b w.salt)) 32 := by
    have h1 := hord.1
    rw [readBE_congr hlow_eq, readBE_congr hmarker_hash] at h1
    exact h1
  have hord_high : readBE (keccak256 (dataMarkerInput w.r w.b w.salt)) 32 < readBE w.next 32 ∨
      ∀ i < 32, w.next i = 0 := by
    rcases hord.2 with hlt | hz
    · left
      rw [readBE_congr hmarker_hash, readBE_congr hnext_eq] at hlt
      exact hlt
    · right
      intro i hi
      rw [← hnext_eq i hi]
      exact hz i hi
  -- Marker-set leaf (perm 36) & 40-level marker-set Merkle path (perms 37..76)
  have hmsLeaf_msg : MsgBytesAgree t 36 0 (markerSetLeafInput w.low w.next w.nextIdx) := by
    unfold markerSetLeafInput
    have h1 := MsgBytesAgree_constSlice h dataHold_msLeaf_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_free t 36 30 32
    have h3 := MsgBytesAgree_free t 36 62 32
    have h4 := MsgBytesAgree_free t 36 94 5
    have hall := MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3) h4
    simpa only [List.append_assoc, List.length_append, bytesList_length] using hall
  have hmsLeaf_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 36)) i =
      keccak256 (markerSetLeafInput w.low w.next w.nextIdx) i := by
    have hh := (hash_from_spec h dataHold_msLeaf_checked
      (by simp [markerSetLeafInput, bytesList, dataHold_msLeafSrcs, expandRun, tagDataMarkerSetLeaf]) hmsLeaf_msg).1
    have hlen : numPadBlocks (markerSetLeafInput w.low w.next w.nextIdx).length = 1 := by
      simp [markerSetLeafInput, bytesList, tagDataMarkerSetLeaf, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  let msLeaf := keccak256 (markerSetLeafInput w.low w.next w.nextIdx)
  have hmsMerkle := merkleChain_from_spec h dataHold_msMerkle_checked hmsLeaf_hash
  have hms_out := public_output_extract h (p := 76) (dst := 79) (by decide) (by decide) (by decide) rfl
  have hmsRoot : ∀ (i : Nat) (hi : i < 32), fields ⟨79 + i, by omega⟩ =
      merkleRoot tagDataMarkerSetNode msLeaf w.msPos w.msSibs 40 i := by
    intro i hi; rw [← appendPublic_left fields digest (k := 79 + i) (by omega), hms_out i hi]; exact hmsMerkle i hi
  have hmsPos : w.msPos < 2 ^ 40 := by
    dsimp only [w, decodeDataHold, extractMerklePos]
    exact packBits_lt (fun l hl => dirBit_le_one h.bitsDir
      (by unfold firstRow numRounds; dsimp [dataHoldSpec, dataHoldGeometry]; omega))
  -- Binding (perms 77..78)
  have hbind_sl_pub : SliceAt dataHold_bindingSrcs 22 (expandRun (.publicRun 0 207)) :=
    SliceAt_at (SliceAt_skip (SliceAt_head _ _))
      (by simp [expandRun_length_const, tagHoldBinding])
  have hbind_msg : MsgBytesAgree t 77 0 (bindingInput tagHoldBinding (extendFin fields) 207) := by
    unfold bindingInput
    have h1 := MsgBytesAgree_constSlice h dataHold_binding_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_pubSlice h dataHold_binding_checked hbind_sl_pub
    have h2' : MsgBytesAgree t 77 22 (bytesList (extendFin fields) 207) := by
      rwa [show bytesList (fun k => appendPublic fields digest (0 + k)) 207 = bytesList (extendFin fields) 207 from
        bytesList_congr (fun k hk => by rw [Nat.zero_add]; exact appendPublic_extendFin fields digest hk)] at h2
    simpa only [List.length_append, bytesList_length] using MsgBytesAgree_append h1 h2'
  have hbind_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 78)) i =
      keccak256 (bindingInput tagHoldBinding (extendFin fields) 207) i := by
    have hh := (hash_from_spec h dataHold_binding_checked
      (by simp [bindingInput, bytesList, dataHold_bindingSrcs, expandRun, tagHoldBinding]) hbind_msg).1
    have hlen : numPadBlocks (bindingInput tagHoldBinding (extendFin fields) 207).length = 2 := by
      simp [bindingInput, bytesList, tagHoldBinding, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  have hbind_out := public_output_extract h (p := 78) (dst := 207) (by decide) (by decide) (by decide) rfl
  have hbind : ∀ (i : Nat) (hi : i < 32), digest ⟨i, hi⟩ =
      keccak256 (bindingInput tagHoldBinding (extendFin fields) 207) i := by
    intro i hi; rw [← appendPublic_right fields digest hi, hbind_out i hi]; exact hbind_hash i hi
  refine ⟨⟨hdpos, hroot⟩, ⟨hmarker_hash, hord_low, hord_high⟩, ⟨hmsPos, hmsRoot⟩, ⟨?_, ?_, ?_, ?_, ?_, hbind⟩⟩
  · rw [← appendPublic_left fields digest (k := 42) (by decide)]; exact publicConst_of_mem h dataHold_pubConsts_check.1
  · rw [← appendPublic_left fields digest (k := 43) (by decide)]; exact publicConst_of_mem h dataHold_pubConsts_check.2.1
  · rw [← appendPublic_left fields digest (k := 44) (by decide)]; exact publicConst_of_mem h dataHold_pubConsts_check.2.2.1
  · rw [← appendPublic_left fields digest (k := 45) (by decide)]; exact publicConst_of_mem h dataHold_pubConsts_check.2.2.2.1
  · rw [← appendPublic_left fields digest (k := 46) (by decide)]; exact publicConst_of_mem h dataHold_pubConsts_check.2.2.2.2

-- Shared marker derivation theorem: DataHold and DataReveal/DataRevoke compute the
-- exact same marker from the same `(r, b, salt)` secrets!
theorem dataHold_dataReveal_shared_marker
    {tHold tRev : Trace}
    {fHold : Fin 207 → Nat} {dHold : Fin 32 → Nat}
    {fRev : Fin 239 → Nat} {dRev : Fin 32 → Nat}
    (hHold : FullTraceSat dataHoldSpec tHold (appendPublic fHold dHold))
    (hRev : FullTraceSat dataRevealSpec tRev (appendPublic fRev dRev))
    (hr : ∀ i < 32, (decodeDataHold tHold).r i = (decodeDataReveal tRev).r i)
    (hb : ∀ i < 32, (decodeDataHold tHold).b i = (decodeDataReveal tRev).b i)
    (hs : ∀ i < 16, (decodeDataHold tHold).salt i = (decodeDataReveal tRev).salt i) :
    ∀ (i : Nat) (hi : i < 32),
      squeezeDigest (outLimb tHold (lastRow 35)) i = fRev ⟨79 + i, by omega⟩ := by
  have hmH := (dataHold_sound hHold).2.1.1
  have hmR := (dataReveal_sound hRev).2.1
  intro i hi
  rw [hmH i hi, hmR i hi]
  unfold dataMarkerInput
  rw [bytesList_congr hr, bytesList_congr hb, bytesList_congr hs]

-- =============================================================================
-- 4. PolicyReveal (2,048 rows, 47 perms, 5 public rule fields, zero remainder)
-- =============================================================================

def polRev_rinSrcs : List ByteSrc :=
  expandRun (.constRun (tagRevealPolicyV2 ++ List.replicate 12 0)) ++
  (expandRun (.publicRun 207 84) ++
  (expandRun (.freeRun 32) ++
   expandRun (.publicRun 291 64)))

def polRev_fpInSrcs : List ByteSrc :=
  expandRun (.constRun tagCoinFingerprintV2) ++
  (expandRun (.freeRun 32) ++
  (expandRun (.carriedRun 0 80) ++
  (expandRun (.constRun (coinV2Tag ++ emptyRuleBytes)) ++
   expandRun (.carriedRun 102 32))))

def polRev_commitSrcs : List ByteSrc := coinV2_commitInSrcs
def polRev_markerSrcs : List ByteSrc := coinV2_markerSrcs

def polRev_fpRemSrcs : List ByteSrc :=
  expandRun (.constRun tagCoinFingerprintV2) ++
  (expandRun (.freeRun 112) ++
   expandRun (.constRun (coinV2Tag ++ emptyRuleBytes ++ emptyRuleBytes)))

def polRev_bindingSrcs : List ByteSrc :=
  expandRun (.constRun tagPolicyRevealBindingV1) ++ expandRun (.publicRun 0 767)

theorem polRev_rin_checked : checkHashSpec policyRevealSpec 0 polRev_rinSrcs = true := by decide
theorem polRev_fpIn_checked : checkHashSpec policyRevealSpec 2 polRev_fpInSrcs = true := by decide
theorem polRev_commitIn_checked : checkHashSpec policyRevealSpec 4 polRev_commitSrcs = true := by decide
theorem polRev_merkle_checked : checkMerkleSpec policyRevealSpec 5 32 tagCoinTreeNode = true := by decide
theorem polRev_marker_checked : checkHashSpec policyRevealSpec 37 polRev_markerSrcs = true := by decide
theorem polRev_fpRem_checked : checkHashSpec policyRevealSpec 38 polRev_fpRemSrcs = true := by decide
theorem polRev_commitRem_checked : checkHashSpec policyRevealSpec 40 polRev_commitSrcs = true := by decide
theorem polRev_binding_checked : checkHashSpec policyRevealSpec 41 polRev_bindingSrcs = true := by decide

private theorem polRev_pubConsts_check :
    policyRevealSpec.publicConsts.contains (42, stmtPolicyReveal) = true ∧
    policyRevealSpec.publicConsts.contains (43, stmtVersion1) = true ∧
    policyRevealSpec.publicConsts.contains (44, 2) = true ∧
    policyRevealSpec.publicConsts.contains (45, 1) = true ∧
    policyRevealSpec.publicConsts.contains (46, purposePolicySpend) = true ∧
    (∀ i < 20, policyRevealSpec.publicConsts.contains (143 + i, 0) = true) ∧
    (∀ i < 20, policyRevealSpec.publicConsts.contains (175 + i, 0) = true) := by
  decide

private theorem polRev_limbTies_and_zero_check :
    (∀ j < 6, (policyRevealSpec.perms[4]'(by decide)).limbTies.contains ⟨80 + j, 89 - 2 * j, 90 - 2 * j⟩ = true) ∧
    (∀ j < 6, (policyRevealSpec.perms[40]'(by decide)).limbTies.contains ⟨86 + j, 89 - 2 * j, 90 - 2 * j⟩ = true) ∧
    (∀ j < 6, policyRevealSpec.zeroCarried.contains (86 + j) = true) := by
  decide

structure PolicyRevealWitness where
  overrideHash : Nat → Nat
  u : Nat → Nat
  r : Nat → Nat
  b : Nat → Nat
  salt : Nat → Nat
  vWord : Nat → Nat
  pos : Nat
  sibs : Nat → Digest32
  u' : Nat → Nat
  r' : Nat → Nat
  b' : Nat → Nat
  salt' : Nat → Nat
  remWord : Nat → Nat

def decodePolicyReveal (t : Trace) : PolicyRevealWitness where
  overrideHash := readTraceSlice t 0 119
  u := readTraceSlice t 2 26
  r := fun i => t 0 (carryBase + i)
  b := fun i => t 0 (carryBase + 32 + i)
  salt := fun i => t 0 (carryBase + 64 + i)
  vWord := amountWordFromPerm t 4
  pos := extractMerklePos t 5 32
  sibs := extractMerkleSib t 5 25
  u' := readTraceSlice t 38 26
  r' := readTraceSlice t 38 58
  b' := readTraceSlice t 38 90
  salt' := readTraceSlice t 38 122
  remWord := amountWordFromPerm t 40

theorem policyReveal_sound
    {t : Trace} {fields : Fin 767 → Nat} {digest : Fin 32 → Nat}
    (h : FullTraceSat policyRevealSpec t (appendPublic fields digest)) :
    let w := decodePolicyReveal t
    let pv := appendPublic fields digest
    let outWord := fun i => pv (143 + i)
    let feeWord := fun i => pv (175 + i)
    let policyAddr := fun i => pv (207 + i)
    let policyCodehash := fun i => pv (227 + i)
    let paramsHash := fun i => pv (259 + i)
    let actionTag := fun i => pv (291 + i)
    let actionSalt := fun i => pv (323 + i)
    let rin := keccak256 (revealPolicyInput policyAddr policyCodehash paramsHash w.overrideHash actionTag actionSalt)
    let inFp := keccak256 (coinFingerprintInput w.u w.r w.b w.salt rin)
    let inCommit := keccak256 (coinCommitmentInput inFp w.vWord)
    let zeroRule : Nat → Nat := fun _ => 0
    let remFp := keccak256 (coinFingerprintInput w.u' w.r' w.b' w.salt' zeroRule)
    let remCommit := keccak256 (coinCommitmentInput remFp w.remWord)
    -- Input opening bound to public 5-field policy hash + 32-level Merkle path
    (validAmountWord w.vWord ∧ amount96 w.vWord < 2 ^ 96 ∧
      w.pos < 2 ^ 32 ∧
      ∀ (i : Nat) (hi : i < 32), fields ⟨47 + i, by omega⟩ = merkleRoot tagCoinTreeNode inCommit w.pos w.sibs 32 i) ∧
    -- Public marker
    (∀ (i : Nat) (hi : i < 32), fields ⟨79 + i, by omega⟩ = keccak256 (coinMarkerInput w.r w.b w.salt) i) ∧
    -- Zero remainder (`amount96 remWord = 0`) + exact conservation `input = out + fee`
    (amount96 w.remWord = 0 ∧
      (∀ i < 32, w.remWord i = 0) ∧
      (∀ (i : Nat) (hi : i < 32), fields ⟨111 + i, by omega⟩ = remCommit i) ∧
      amount96 outWord < 2 ^ 96 ∧ amount96 feeWord < 2 ^ 96 ∧
      amount96 w.vWord = amount96 outWord + amount96 feeWord) ∧
    -- Fixed discriminators & 767-byte binding digest
    (fields ⟨42, by decide⟩ = stmtPolicyReveal ∧
      fields ⟨43, by decide⟩ = stmtVersion1 ∧
      fields ⟨44, by decide⟩ = 2 ∧
      fields ⟨45, by decide⟩ = 1 ∧
      fields ⟨46, by decide⟩ = purposePolicySpend ∧
      ∀ (i : Nat) (hi : i < 32), digest ⟨i, hi⟩ = keccak256 (bindingInput tagPolicyRevealBindingV1 (extendFin fields) 767) i) := by
  let w := decodePolicyReveal t
  let pv := appendPublic fields digest
  let policyAddr := fun i => pv (207 + i)
  let policyCodehash := fun i => pv (227 + i)
  let paramsHash := fun i => pv (259 + i)
  let actionTag := fun i => pv (291 + i)
  let actionSalt := fun i => pv (323 + i)
  -- RIN (perms 0..1)
  have hrin_sl_p1 : SliceAt polRev_rinSrcs 35 (expandRun (.publicRun 207 84)) :=
    SliceAt_at (SliceAt_skip (SliceAt_head _ _))
      (by simp [expandRun_length_const, tagRevealPolicyV2])
  have hrin_sl_p2 : SliceAt polRev_rinSrcs 151 (expandRun (.publicRun 291 64)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_head _ _))))
      (by simp [expandRun_length_const, expandRun_length_pub, expandRun_length_free, tagRevealPolicyV2])
  have hpub84 : bytesList policyAddr 20 ++ bytesList policyCodehash 32 ++ bytesList paramsHash 32 =
      bytesList (fun k => pv (207 + k)) 84 := by
    have h1 := bytesList_split (fun k => pv (207 + k)) 20 64
    have h2 := bytesList_split (fun k => pv (207 + (20 + k))) 32 32
    rw [show (84 : Nat) = 20 + 64 from rfl, h1, show (64 : Nat) = 32 + 32 from rfl, h2]
    simp only [List.append_assoc]
    rw [show bytesList policyCodehash 32 = bytesList (fun k => pv (207 + (20 + k))) 32 from
          bytesList_congr (fun k _ => by dsimp only [policyCodehash]; congr 1; omega),
        show bytesList paramsHash 32 = bytesList (fun k => pv (207 + (20 + (32 + k)))) 32 from
          bytesList_congr (fun k _ => by dsimp only [paramsHash]; congr 1; omega)]
  have hpub64 : bytesList actionTag 32 ++ bytesList actionSalt 32 =
      bytesList (fun k => pv (291 + k)) 64 := by
    have h1 := bytesList_split (fun k => pv (291 + k)) 32 32
    rw [show (64 : Nat) = 32 + 32 from rfl, h1]
    rw [show bytesList actionSalt 32 = bytesList (fun k => pv (291 + (32 + k))) 32 from
          bytesList_congr (fun k _ => by dsimp only [actionSalt]; congr 1; omega)]
  have hrin_msg : MsgBytesAgree t 0 0
      (revealPolicyInput policyAddr policyCodehash paramsHash w.overrideHash actionTag actionSalt) := by
    unfold revealPolicyInput
    have h1 := MsgBytesAgree_constSlice h polRev_rin_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_pubSlice h polRev_rin_checked hrin_sl_p1
    rw [← hpub84] at h2
    have h3 := MsgBytesAgree_free t 0 119 32
    have h4 := MsgBytesAgree_pubSlice h polRev_rin_checked hrin_sl_p2
    rw [← hpub64] at h4
    have hall := MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3) h4
    simpa only [List.append_assoc, List.length_append, bytesList_length, List.length_replicate] using hall
  have hrin_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 1)) i =
      keccak256 (revealPolicyInput policyAddr policyCodehash paramsHash w.overrideHash actionTag actionSalt) i := by
    have hh := (hash_from_spec h polRev_rin_checked
      (by simp [revealPolicyInput, bytesList, polRev_rinSrcs, expandRun, tagRevealPolicyV2]) hrin_msg).1
    have hlen : numPadBlocks (revealPolicyInput policyAddr policyCodehash paramsHash w.overrideHash actionTag actionSalt).length = 2 := by
      simp [revealPolicyInput, bytesList, tagRevealPolicyV2, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  -- Input fingerprint F (perms 2..3) reading carried RIN at col 102..133
  have hfp_sl_rbs : SliceAt polRev_fpInSrcs 58 (expandRun (.carriedRun 0 80)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))
      (by simp [expandRun_length_const, expandRun_length_free, tagCoinFingerprintV2])
  have hfp_sl_mid : SliceAt polRev_fpInSrcs 138 (expandRun (.constRun (coinV2Tag ++ emptyRuleBytes))) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_head _ _))))
      (by simp [expandRun_length_const, expandRun_length_free, expandRun_length_carried, tagCoinFingerprintV2])
  have hfp_sl_rin : SliceAt polRev_fpInSrcs 172 (expandRun (.carriedRun 102 32)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))))
      (by simp [expandRun_length_const, expandRun_length_free, expandRun_length_carried,
                tagCoinFingerprintV2, coinV2Tag, emptyRuleBytes])
  have hfp_rin_c := MsgBytesAgree_carriedSlice h polRev_fpIn_checked (by decide) hfp_sl_rin
  have hrin_bytes : ∀ i < 32, t 0 (carryBase + 102 + i) < 256 := by
    intro i hi; rw [show carryBase + 102 + i = carryBase + (102 + i) by omega]; exact hfp_rin_c.1 i hi
  have hrin_co := carried_output_extract h (p := 1) (co := ⟨102, none⟩) (by decide) (by decide) (by decide) rfl hrin_bytes trivial
  let rin := keccak256 (revealPolicyInput policyAddr policyCodehash paramsHash w.overrideHash actionTag actionSalt)
  have hrin_eq : bytesList (fun k => t 0 (carryBase + (102 + k))) 32 = bytesList rin 32 := by
    apply bytesList_congr
    intro k hk
    rw [show carryBase + (102 + k) = carryBase + 102 + k by omega, hrin_co k hk, hrin_hash k hk]
  have hfpIn_msg : MsgBytesAgree t 2 0 (coinFingerprintInput w.u w.r w.b w.salt rin) := by
    unfold coinFingerprintInput
    have h1 := MsgBytesAgree_constSlice h polRev_fpIn_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_free t 2 26 32
    have h3 : MsgBytesAgree t 2 58 (bytesList w.r 32 ++ bytesList w.b 32 ++ bytesList w.salt 16) := by
      have hc := (MsgBytesAgree_carriedSlice h polRev_fpIn_checked (by decide) hfp_sl_rbs).2
      rwa [← rbs_bytesList t] at hc
    have h4 := MsgBytesAgree_constSlice h polRev_fpIn_checked hfp_sl_mid
    have h5 := hfp_rin_c.2
    rw [hrin_eq] at h5
    have hall := MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3) h4) h5
    simpa only [List.append_assoc, List.length_append, bytesList_length] using hall
  have hfpIn_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 3)) i =
      keccak256 (coinFingerprintInput w.u w.r w.b w.salt rin) i := by
    have hh := (hash_from_spec h polRev_fpIn_checked
      (by simp [coinFingerprintInput, bytesList, polRev_fpInSrcs, expandRun, tagCoinFingerprintV2, coinV2Tag, emptyRuleBytes]) hfpIn_msg).1
    have hlen : numPadBlocks (coinFingerprintInput w.u w.r w.b w.salt rin).length = 2 := by
      simp [coinFingerprintInput, bytesList, tagCoinFingerprintV2, coinV2Tag, emptyRuleBytes, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  -- Input commitment C (perm 4) & 32-level Merkle path (perms 5..36)
  let inFp := keccak256 (coinFingerprintInput w.u w.r w.b w.salt rin)
  have hc_sl_z20 : SliceAt polRev_commitSrcs 59 (expandRun (.zeroRun 20)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))
      (by simp [expandRun_length_const, expandRun_length_prev, tagCoinCommitment, coinV2Tag])
  have hcommitIn_msg : MsgBytesAgree t 4 0 (coinCommitmentInput inFp w.vWord) := by
    unfold coinCommitmentInput
    have h1 := MsgBytesAgree_constSlice h polRev_commitIn_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_prev h (start := 4) (off := 27) (by decide) (by decide) (by decide) rfl hfpIn_hash
    have h3 := MsgBytesAgree_zeroSlice h polRev_commitIn_checked hc_sl_z20
    have h4 := MsgBytesAgree_free t 4 79 12
    have hall := MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3) h4
    rw [show bytesList w.vWord 32 = List.replicate 20 0 ++ bytesList (readTraceSlice t 4 79) 12 from
      amountWordFromPerm_bytesList t 4]
    simpa only [List.append_assoc, List.length_append, bytesList_length, List.length_replicate] using hall
  have hcommitIn_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 4)) i =
      keccak256 (coinCommitmentInput inFp w.vWord) i := by
    have hh := (hash_from_spec h polRev_commitIn_checked
      (by simp [coinCommitmentInput, bytesList, polRev_commitSrcs, coinV2_commitInSrcs, expandRun, tagCoinCommitment, coinV2Tag]) hcommitIn_msg).1
    have hlen : numPadBlocks (coinCommitmentInput inFp w.vWord).length = 1 := by
      simp [coinCommitmentInput, bytesList, tagCoinCommitment, coinV2Tag, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  let inCommit := keccak256 (coinCommitmentInput inFp w.vWord)
  have hmerkle := merkleChain_from_spec h polRev_merkle_checked hcommitIn_hash
  have hroot_out := public_output_extract h (p := 36) (dst := 47) (by decide) (by decide) (by decide) rfl
  have hroot : ∀ (i : Nat) (hi : i < 32), fields ⟨47 + i, by omega⟩ = merkleRoot tagCoinTreeNode inCommit w.pos w.sibs 32 i := by
    intro i hi; rw [← appendPublic_left fields digest (k := 47 + i) (by omega), hroot_out i hi]; exact hmerkle i hi
  have hpos : w.pos < 2 ^ 32 := by
    dsimp only [w, decodePolicyReveal, extractMerklePos]
    exact packBits_lt (fun l hl => dirBit_le_one h.bitsDir
      (by unfold firstRow numRounds; dsimp [policyRevealSpec, policyRevealGeometry]; omega))
  -- Marker (perm 37)
  have hm_sl_rbs : SliceAt polRev_markerSrcs 21 (expandRun (.carriedRun 0 80)) :=
    SliceAt_at (SliceAt_skip (SliceAt_head _ _))
      (by simp [expandRun_length_const, tagCoinMarkerV2])
  have hmarker_msg : MsgBytesAgree t 37 0 (coinMarkerInput w.r w.b w.salt) := by
    unfold coinMarkerInput
    have h1 := MsgBytesAgree_constSlice h polRev_marker_checked (SliceAt_head _ _)
    have h2 : MsgBytesAgree t 37 21 (bytesList w.r 32 ++ bytesList w.b 32 ++ bytesList w.salt 16) := by
      have hc := (MsgBytesAgree_carriedSlice h polRev_marker_checked (by decide) hm_sl_rbs).2
      rwa [← rbs_bytesList t] at hc
    simpa only [List.append_assoc, List.length_append, bytesList_length] using MsgBytesAgree_append h1 h2
  have hmarker_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 37)) i =
      keccak256 (coinMarkerInput w.r w.b w.salt) i := by
    have hh := (hash_from_spec h polRev_marker_checked
      (by simp [coinMarkerInput, bytesList, polRev_markerSrcs, coinV2_markerSrcs, expandRun, tagCoinMarkerV2]) hmarker_msg).1
    have hlen : numPadBlocks (coinMarkerInput w.r w.b w.salt).length = 1 := by
      simp [coinMarkerInput, bytesList, tagCoinMarkerV2, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  have hmarker_out := public_output_extract h (p := 37) (dst := 79) (by decide) (by decide) (by decide) rfl
  have hmarker : ∀ (i : Nat) (hi : i < 32), fields ⟨79 + i, by omega⟩ = keccak256 (coinMarkerInput w.r w.b w.salt) i := by
    intro i hi; rw [← appendPublic_left fields digest (k := 79 + i) (by omega), hmarker_out i hi]; exact hmarker_hash i hi
  -- Remainder F' (perms 38..39) & C' (perm 40)
  let zeroRule : Nat → Nat := fun _ => 0
  have hfpR_sl_end : SliceAt polRev_fpRemSrcs 138 (expandRun (.constRun (coinV2Tag ++ emptyRuleBytes ++ emptyRuleBytes))) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))
      (by simp [expandRun_length_const, expandRun_length_free, tagCoinFingerprintV2])
  have hfpRem_msg : MsgBytesAgree t 38 0 (coinFingerprintInput w.u' w.r' w.b' w.salt' zeroRule) := by
    unfold coinFingerprintInput
    have h1 := MsgBytesAgree_constSlice h polRev_fpRem_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_free t 38 26 32
    have h3 := MsgBytesAgree_free t 38 58 32
    have h4 := MsgBytesAgree_free t 38 90 32
    have h5 := MsgBytesAgree_free t 38 122 16
    have h6 := MsgBytesAgree_constSlice h polRev_fpRem_checked hfpR_sl_end
    have hz : emptyRuleBytes = bytesList zeroRule 32 := by decide
    have hall := MsgBytesAgree_append
      (MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3) h4) h5) h6
    rw [hz] at hall
    simpa only [List.append_assoc, List.length_append, bytesList_length] using hall
  have hfpRem_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 39)) i =
      keccak256 (coinFingerprintInput w.u' w.r' w.b' w.salt' zeroRule) i := by
    have hh := (hash_from_spec h polRev_fpRem_checked
      (by simp [coinFingerprintInput, bytesList, polRev_fpRemSrcs, expandRun, tagCoinFingerprintV2, coinV2Tag, emptyRuleBytes]) hfpRem_msg).1
    have hlen : numPadBlocks (coinFingerprintInput w.u' w.r' w.b' w.salt' zeroRule).length = 2 := by
      simp [coinFingerprintInput, bytesList, tagCoinFingerprintV2, coinV2Tag, emptyRuleBytes, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  let remFp := keccak256 (coinFingerprintInput w.u' w.r' w.b' w.salt' zeroRule)
  have hcommitRem_msg : MsgBytesAgree t 40 0 (coinCommitmentInput remFp w.remWord) := by
    unfold coinCommitmentInput
    have h1 := MsgBytesAgree_constSlice h polRev_commitRem_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_prev h (start := 40) (off := 27) (by decide) (by decide) (by decide) rfl hfpRem_hash
    have h3 := MsgBytesAgree_zeroSlice h polRev_commitRem_checked hc_sl_z20
    have h4 := MsgBytesAgree_free t 40 79 12
    have hall := MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3) h4
    rw [show bytesList w.remWord 32 = List.replicate 20 0 ++ bytesList (readTraceSlice t 40 79) 12 from
      amountWordFromPerm_bytesList t 40]
    simpa only [List.append_assoc, List.length_append, bytesList_length, List.length_replicate] using hall
  have hcommitRem_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 40)) i =
      keccak256 (coinCommitmentInput remFp w.remWord) i := by
    have hh := (hash_from_spec h polRev_commitRem_checked
      (by simp [coinCommitmentInput, bytesList, polRev_commitSrcs, coinV2_commitInSrcs, expandRun, tagCoinCommitment, coinV2Tag]) hcommitRem_msg).1
    have hlen : numPadBlocks (coinCommitmentInput remFp w.remWord).length = 1 := by
      simp [coinCommitmentInput, bytesList, tagCoinCommitment, coinV2Tag, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  have hrem_out := public_output_extract h (p := 40) (dst := 111) (by decide) (by decide) (by decide) rfl
  have hrem : ∀ (i : Nat) (hi : i < 32), fields ⟨111 + i, by omega⟩ = keccak256 (coinCommitmentInput remFp w.remWord) i := by
    intro i hi; rw [← appendPublic_left fields digest (k := 111 + i) (by omega), hrem_out i hi]; exact hcommitRem_hash i hi
  -- Zero remainder + conservation (`v = out + fee`)
  have hv_valid : validAmountWord w.vWord := amountWordFromPerm_valid h (p := 4) (by decide)
  have hrem_valid : validAmountWord w.remWord := amountWordFromPerm_valid h (p := 40) (by decide)
  have hv_ties : ∀ j < 6, t 0 (carryBase + 80 + j) = amountLimb w.vWord j :=
    amountWordFromPerm_limb_eq h (p := 4) (cBase := 80) (by decide) (by decide) (by decide) polRev_limbTies_and_zero_check.1
  have hrem_ties : ∀ j < 6, t 0 (carryBase + 86 + j) = amountLimb w.remWord j :=
    amountWordFromPerm_limb_eq h (p := 40) (cBase := 86) (by decide) (by decide) (by decide) polRev_limbTies_and_zero_check.2.1
  have hrem_limbs_zero : ∀ j < 6, amountLimb w.remWord j = 0 := by
    intro j hj
    have hz := zeroCarried_of_mem h (polRev_limbTies_and_zero_check.2.2 j hj)
    have ht := hrem_ties j hj
    rw [show carryBase + 86 + j = carryBase + (86 + j) by omega] at ht
    omega
  have hrem_zero : amount96 w.remWord = 0 := by
    rw [amount96_limbs hrem_valid, hrem_limbs_zero 0 (by decide), hrem_limbs_zero 1 (by decide),
        hrem_limbs_zero 2 (by decide), hrem_limbs_zero 3 (by decide),
        hrem_limbs_zero 4 (by decide), hrem_limbs_zero 5 (by decide)]
  have hrem_bytes_zero : ∀ i < 32, w.remWord i = 0 :=
    (readBE_eq_zero_iff hrem_valid.2).mp hrem_zero
  have hout_z : ∀ i < 20, pv (143 + i) = 0 := fun i hi => publicConst_of_mem h (polRev_pubConsts_check.2.2.2.2.2.1 i hi)
  have hfee_z : ∀ i < 20, pv (175 + i) = 0 := fun i hi => publicConst_of_mem h (polRev_pubConsts_check.2.2.2.2.2.2 i hi)
  obtain ⟨hv_lt, hout_lt, _, hfee_lt, hcons_eq⟩ :=
    conservation_extract h (cons := ⟨80, 86, 92, 143, 175⟩) rfl (by decide) (by decide)
      hv_valid hrem_valid hout_z hfee_z (by decide) (by decide) hv_ties hrem_ties
  have hcons_no_rem : amount96 w.vWord = amount96 (fun i => pv (143 + i)) + amount96 (fun i => pv (175 + i)) := by
    dsimp only [] at hcons_eq
    rw [hrem_zero, Nat.add_zero] at hcons_eq
    exact hcons_eq
  -- Binding (perms 41..46)
  have hbind_sl_pub : SliceAt polRev_bindingSrcs 31 (expandRun (.publicRun 0 767)) :=
    SliceAt_at (SliceAt_skip (SliceAt_head _ _))
      (by simp [expandRun_length_const, tagPolicyRevealBindingV1])
  have hbind_msg : MsgBytesAgree t 41 0 (bindingInput tagPolicyRevealBindingV1 (extendFin fields) 767) := by
    unfold bindingInput
    have h1 := MsgBytesAgree_constSlice h polRev_binding_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_pubSlice h polRev_binding_checked hbind_sl_pub
    have h2' : MsgBytesAgree t 41 31 (bytesList (extendFin fields) 767) := by
      rwa [show bytesList (fun k => appendPublic fields digest (0 + k)) 767 = bytesList (extendFin fields) 767 from
        bytesList_congr (fun k hk => by rw [Nat.zero_add]; exact appendPublic_extendFin fields digest hk)] at h2
    simpa only [List.length_append, bytesList_length] using MsgBytesAgree_append h1 h2'
  have hbind_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 46)) i =
      keccak256 (bindingInput tagPolicyRevealBindingV1 (extendFin fields) 767) i := by
    have hh := (hash_from_spec h polRev_binding_checked
      (by simp [bindingInput, bytesList, polRev_bindingSrcs, expandRun, tagPolicyRevealBindingV1]) hbind_msg).1
    have hlen : numPadBlocks (bindingInput tagPolicyRevealBindingV1 (extendFin fields) 767).length = 6 := by
      simp [bindingInput, bytesList, tagPolicyRevealBindingV1, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  have hbind_out := public_output_extract h (p := 46) (dst := 767) (by decide) (by decide) (by decide) rfl
  have hbind : ∀ (i : Nat) (hi : i < 32), digest ⟨i, hi⟩ =
      keccak256 (bindingInput tagPolicyRevealBindingV1 (extendFin fields) 767) i := by
    intro i hi; rw [← appendPublic_right fields digest hi, hbind_out i hi]; exact hbind_hash i hi
  refine ⟨⟨hv_valid, hv_lt, hpos, hroot⟩, hmarker,
          ⟨hrem_zero, hrem_bytes_zero, hrem, hout_lt, hfee_lt, hcons_no_rem⟩,
          ⟨?_, ?_, ?_, ?_, ?_, hbind⟩⟩
  · rw [← appendPublic_left fields digest (k := 42) (by decide)]; exact publicConst_of_mem h polRev_pubConsts_check.1
  · rw [← appendPublic_left fields digest (k := 43) (by decide)]; exact publicConst_of_mem h polRev_pubConsts_check.2.1
  · rw [← appendPublic_left fields digest (k := 44) (by decide)]; exact publicConst_of_mem h polRev_pubConsts_check.2.2.1
  · rw [← appendPublic_left fields digest (k := 45) (by decide)]; exact publicConst_of_mem h polRev_pubConsts_check.2.2.2.1
  · rw [← appendPublic_left fields digest (k := 46) (by decide)]; exact publicConst_of_mem h polRev_pubConsts_check.2.2.2.2.1

-- =============================================================================
-- 5. KnowAction (256 rows, 4 perms, 273-byte binding)
-- =============================================================================

def knowAction_actSrcs : List ByteSrc :=
  expandRun (.constRun tagPolicyActionV1) ++
  (expandRun (.freeRun 32) ++
   expandRun (.publicRun 137 32))

def knowAction_bindingSrcs : List ByteSrc :=
  expandRun (.constRun tagActionBindingV1) ++ expandRun (.publicRun 0 273)

theorem knowAction_act_checked : checkHashSpec knowActionSpec 0 knowAction_actSrcs = true := by decide
theorem knowAction_binding_checked : checkHashSpec knowActionSpec 1 knowAction_bindingSrcs = true := by decide

private theorem knowAction_pubConsts_check :
    knowActionSpec.publicConsts.contains (42, stmtKnowAction) = true ∧
    knowActionSpec.publicConsts.contains (43, stmtVersion1) = true ∧
    knowActionSpec.publicConsts.contains (44, purposeAction) = true := by
  decide

def decodeKnowActionRoot (t : Trace) : Nat → Nat := readTraceSlice t 0 23

theorem knowAction_sound
    {t : Trace} {fields : Fin 273 → Nat} {digest : Fin 32 → Nat}
    (h : FullTraceSat knowActionSpec t (appendPublic fields digest)) :
    let actionRoot := decodeKnowActionRoot t
    let actionSalt := fun i => appendPublic fields digest (137 + i)
    -- Action tag preimage proof
    (∀ (i : Nat) (hi : i < 32), fields ⟨105 + i, by omega⟩ = keccak256 (policyActionInput actionRoot actionSalt) i) ∧
    -- Discriminators & 273-byte binding digest (covering policy, marker, nonce, debit, expiry, calldata_hash)
    (fields ⟨42, by decide⟩ = stmtKnowAction ∧
      fields ⟨43, by decide⟩ = stmtVersion1 ∧
      fields ⟨44, by decide⟩ = purposeAction ∧
      ∀ (i : Nat) (hi : i < 32), digest ⟨i, hi⟩ = keccak256 (bindingInput tagActionBindingV1 (extendFin fields) 273) i) := by
  let actionRoot := decodeKnowActionRoot t
  let actionSalt := fun i => appendPublic fields digest (137 + i)
  have hact_sl_salt : SliceAt knowAction_actSrcs 55 (expandRun (.publicRun 137 32)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))
      (by simp [expandRun_length_const, expandRun_length_free, tagPolicyActionV1])
  have hact_msg : MsgBytesAgree t 0 0 (policyActionInput actionRoot actionSalt) := by
    unfold policyActionInput
    have h1 := MsgBytesAgree_constSlice h knowAction_act_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_free t 0 23 32
    have h3 := MsgBytesAgree_pubSlice h knowAction_act_checked hact_sl_salt
    simpa only [List.append_assoc, List.length_append, bytesList_length] using MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3
  have hact_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 0)) i =
      keccak256 (policyActionInput actionRoot actionSalt) i := by
    have hh := (hash_from_spec h knowAction_act_checked
      (by simp [policyActionInput, bytesList, knowAction_actSrcs, expandRun, tagPolicyActionV1]) hact_msg).1
    have hlen : numPadBlocks (policyActionInput actionRoot actionSalt).length = 1 := by
      simp [policyActionInput, bytesList, tagPolicyActionV1, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  have hact_out := public_output_extract h (p := 0) (dst := 105) (by decide) (by decide) (by decide) rfl
  have hact : ∀ (i : Nat) (hi : i < 32), fields ⟨105 + i, by omega⟩ = keccak256 (policyActionInput actionRoot actionSalt) i := by
    intro i hi; rw [← appendPublic_left fields digest (k := 105 + i) (by omega), hact_out i hi]; exact hact_hash i hi
  -- Binding (perms 1..3)
  have hbind_sl_pub : SliceAt knowAction_bindingSrcs 24 (expandRun (.publicRun 0 273)) :=
    SliceAt_at (SliceAt_skip (SliceAt_head _ _))
      (by simp [expandRun_length_const, tagActionBindingV1])
  have hbind_msg : MsgBytesAgree t 1 0 (bindingInput tagActionBindingV1 (extendFin fields) 273) := by
    unfold bindingInput
    have h1 := MsgBytesAgree_constSlice h knowAction_binding_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_pubSlice h knowAction_binding_checked hbind_sl_pub
    have h2' : MsgBytesAgree t 1 24 (bytesList (extendFin fields) 273) := by
      rwa [show bytesList (fun k => appendPublic fields digest (0 + k)) 273 = bytesList (extendFin fields) 273 from
        bytesList_congr (fun k hk => by rw [Nat.zero_add]; exact appendPublic_extendFin fields digest hk)] at h2
    simpa only [List.length_append, bytesList_length] using MsgBytesAgree_append h1 h2'
  have hbind_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 3)) i =
      keccak256 (bindingInput tagActionBindingV1 (extendFin fields) 273) i := by
    have hh := (hash_from_spec h knowAction_binding_checked
      (by simp [bindingInput, bytesList, knowAction_bindingSrcs, expandRun, tagActionBindingV1]) hbind_msg).1
    have hlen : numPadBlocks (bindingInput tagActionBindingV1 (extendFin fields) 273).length = 3 := by
      simp [bindingInput, bytesList, tagActionBindingV1, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  have hbind_out := public_output_extract h (p := 3) (dst := 273) (by decide) (by decide) (by decide) rfl
  have hbind : ∀ (i : Nat) (hi : i < 32), digest ⟨i, hi⟩ =
      keccak256 (bindingInput tagActionBindingV1 (extendFin fields) 273) i := by
    intro i hi; rw [← appendPublic_right fields digest hi, hbind_out i hi]; exact hbind_hash i hi
  refine ⟨hact, ?_, ?_, ?_, hbind⟩
  · rw [← appendPublic_left fields digest (k := 42) (by decide)]; exact publicConst_of_mem h knowAction_pubConsts_check.1
  · rw [← appendPublic_left fields digest (k := 43) (by decide)]; exact publicConst_of_mem h knowAction_pubConsts_check.2.1
  · rw [← appendPublic_left fields digest (k := 44) (by decide)]; exact publicConst_of_mem h knowAction_pubConsts_check.2.2

-- =============================================================================
-- 6. KnowPreimage (256 rows, 3 perms, 161-byte binding)
-- =============================================================================

def knowPreimage_preSrcs : List ByteSrc :=
  expandRun (.constRun tagPolicyPreimageV1) ++ expandRun (.freeRun 32)

def knowPreimage_bindingSrcs : List ByteSrc :=
  expandRun (.constRun tagPreimageBindingV1) ++ expandRun (.publicRun 0 161)

theorem knowPreimage_pre_checked : checkHashSpec knowPreimageSpec 0 knowPreimage_preSrcs = true := by decide
theorem knowPreimage_binding_checked : checkHashSpec knowPreimageSpec 1 knowPreimage_bindingSrcs = true := by decide

private theorem knowPreimage_pubConsts_check :
    knowPreimageSpec.publicConsts.contains (42, stmtKnowPreimage) = true ∧
    knowPreimageSpec.publicConsts.contains (43, stmtVersion1) = true ∧
    knowPreimageSpec.publicConsts.contains (44, purposePreimage) = true := by
  decide

def decodeKnowPreimageX (t : Trace) : Nat → Nat := readTraceSlice t 0 25

theorem knowPreimage_sound
    {t : Trace} {fields : Fin 161 → Nat} {digest : Fin 32 → Nat}
    (h : FullTraceSat knowPreimageSpec t (appendPublic fields digest)) :
    let x := decodeKnowPreimageX t
    -- Preimage proof `K(policy-preimage/v1, x) = y`
    (∀ (i : Nat) (hi : i < 32), fields ⟨65 + i, by omega⟩ = keccak256 (policyPreimageInput x) i) ∧
    -- Discriminators & 161-byte binding digest (covering chain, version, domain, policy, y, context)
    (fields ⟨42, by decide⟩ = stmtKnowPreimage ∧
      fields ⟨43, by decide⟩ = stmtVersion1 ∧
      fields ⟨44, by decide⟩ = purposePreimage ∧
      ∀ (i : Nat) (hi : i < 32), digest ⟨i, hi⟩ = keccak256 (bindingInput tagPreimageBindingV1 (extendFin fields) 161) i) := by
  let x := decodeKnowPreimageX t
  have hpre_msg : MsgBytesAgree t 0 0 (policyPreimageInput x) := by
    unfold policyPreimageInput
    exact MsgBytesAgree_append (MsgBytesAgree_constSlice h knowPreimage_pre_checked (SliceAt_head _ _))
      (MsgBytesAgree_free t 0 25 32)
  have hpre_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 0)) i =
      keccak256 (policyPreimageInput x) i := by
    have hh := (hash_from_spec h knowPreimage_pre_checked
      (by simp [policyPreimageInput, bytesList, knowPreimage_preSrcs, expandRun, tagPolicyPreimageV1]) hpre_msg).1
    have hlen : numPadBlocks (policyPreimageInput x).length = 1 := by
      simp [policyPreimageInput, bytesList, tagPolicyPreimageV1, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  have hpre_out := public_output_extract h (p := 0) (dst := 65) (by decide) (by decide) (by decide) rfl
  have hpre : ∀ (i : Nat) (hi : i < 32), fields ⟨65 + i, by omega⟩ = keccak256 (policyPreimageInput x) i := by
    intro i hi; rw [← appendPublic_left fields digest (k := 65 + i) (by omega), hpre_out i hi]; exact hpre_hash i hi
  -- Binding (perms 1..2)
  have hbind_sl_pub : SliceAt knowPreimage_bindingSrcs 26 (expandRun (.publicRun 0 161)) :=
    SliceAt_at (SliceAt_skip (SliceAt_head _ _))
      (by simp [expandRun_length_const, tagPreimageBindingV1])
  have hbind_msg : MsgBytesAgree t 1 0 (bindingInput tagPreimageBindingV1 (extendFin fields) 161) := by
    unfold bindingInput
    have h1 := MsgBytesAgree_constSlice h knowPreimage_binding_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_pubSlice h knowPreimage_binding_checked hbind_sl_pub
    have h2' : MsgBytesAgree t 1 26 (bytesList (extendFin fields) 161) := by
      rwa [show bytesList (fun k => appendPublic fields digest (0 + k)) 161 = bytesList (extendFin fields) 161 from
        bytesList_congr (fun k hk => by rw [Nat.zero_add]; exact appendPublic_extendFin fields digest hk)] at h2
    simpa only [List.length_append, bytesList_length] using MsgBytesAgree_append h1 h2'
  have hbind_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 2)) i =
      keccak256 (bindingInput tagPreimageBindingV1 (extendFin fields) 161) i := by
    have hh := (hash_from_spec h knowPreimage_binding_checked
      (by simp [bindingInput, bytesList, knowPreimage_bindingSrcs, expandRun, tagPreimageBindingV1]) hbind_msg).1
    have hlen : numPadBlocks (bindingInput tagPreimageBindingV1 (extendFin fields) 161).length = 2 := by
      simp [bindingInput, bytesList, tagPreimageBindingV1, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  have hbind_out := public_output_extract h (p := 2) (dst := 161) (by decide) (by decide) (by decide) rfl
  have hbind : ∀ (i : Nat) (hi : i < 32), digest ⟨i, hi⟩ =
      keccak256 (bindingInput tagPreimageBindingV1 (extendFin fields) 161) i := by
    intro i hi; rw [← appendPublic_right fields digest hi, hbind_out i hi]; exact hbind_hash i hi
  refine ⟨hpre, ?_, ?_, ?_, hbind⟩
  · rw [← appendPublic_left fields digest (k := 42) (by decide)]; exact publicConst_of_mem h knowPreimage_pubConsts_check.1
  · rw [← appendPublic_left fields digest (k := 43) (by decide)]; exact publicConst_of_mem h knowPreimage_pubConsts_check.2.1
  · rw [← appendPublic_left fields digest (k := 44) (by decide)]; exact publicConst_of_mem h knowPreimage_pubConsts_check.2.2

end Ghost.Circuits

#print axioms Ghost.Circuits.coinRevealV1_sound
#print axioms Ghost.Circuits.dataReveal_sound
#print axioms Ghost.Circuits.dataHold_sound
#print axioms Ghost.Circuits.dataHold_dataReveal_shared_marker
#print axioms Ghost.Circuits.policyReveal_sound
#print axioms Ghost.Circuits.knowAction_sound
#print axioms Ghost.Circuits.knowPreimage_sound
