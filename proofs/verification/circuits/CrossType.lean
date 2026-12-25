/- Unconditional cross-type and cross-domain disjointness (`L7` and domain separation).
   Defines the canonical tagged preimages for every Ghost commitment, fingerprint,
   marker, Merkle node, policy object, and statement binding, and proves unconditionally
   that opening the same digest across distinct domains (in particular coin vs. data
   commitment) yields two distinct preimages with equal Keccak-256 output. -/
import KeccakBridge

namespace Ghost.Circuits

-- Canonical tagged preimage constructors matching `proofs/src/hash.rs` & `ScheduleSpecs.lean`.

def coinFingerprintInput (u r b salt rule : Nat → Nat) : List Nat :=
  tagCoinFingerprintV2 ++
  bytesList u 32 ++ bytesList r 32 ++ bytesList b 32 ++ bytesList salt 16 ++
  coinV2Tag ++ emptyRuleBytes ++ bytesList rule 32

def coinCommitmentInput (fp vWord : Nat → Nat) : List Nat :=
  tagCoinCommitment ++ coinV2Tag ++ bytesList fp 32 ++ bytesList vWord 32

def coinMarkerInput (r b salt : Nat → Nat) : List Nat :=
  tagCoinMarkerV2 ++ bytesList r 32 ++ bytesList b 32 ++ bytesList salt 16

def dataFingerprintInput (u r b salt cf rule : Nat → Nat) : List Nat :=
  tagDataFingerprintV2 ++
  bytesList u 32 ++ bytesList r 32 ++ bytesList b 32 ++ bytesList salt 16 ++
  dataV2Tag ++ bytesList cf 32 ++ bytesList rule 32

def dataCommitmentInput (fp : Nat → Nat) : List Nat :=
  tagDataCommitment ++ dataV2Tag ++ dataReserveWord ++ bytesList fp 32

def dataMarkerInput (r b salt : Nat → Nat) : List Nat :=
  tagDataMarkerV2 ++ bytesList r 32 ++ bytesList b 32 ++ bytesList salt 16

def revealPolicyInput (policyAddr policyCodehash paramsHash overrideHash actionTag actionSalt : Nat → Nat) : List Nat :=
  tagRevealPolicyV2 ++ List.replicate 12 0 ++
  bytesList policyAddr 20 ++ bytesList policyCodehash 32 ++ bytesList paramsHash 32 ++
  bytesList overrideHash 32 ++ bytesList actionTag 32 ++ bytesList actionSalt 32

def policyOverrideInput (secret : Nat → Nat) : List Nat :=
  tagPolicyOverrideV1 ++ bytesList secret 32

def markerSetLeafInput (low next nextIdx : Nat → Nat) : List Nat :=
  tagDataMarkerSetLeaf ++ bytesList low 32 ++ bytesList next 32 ++ bytesList nextIdx 5

def policyActionInput (actionRoot actionSalt : Nat → Nat) : List Nat :=
  tagPolicyActionV1 ++ bytesList actionRoot 32 ++ bytesList actionSalt 32

def policyPreimageInput (x : Nat → Nat) : List Nat :=
  tagPolicyPreimageV1 ++ bytesList x 32

def bindingInput (tag : List Nat) (fields : Nat → Nat) (len : Nat) : List Nat :=
  tag ++ bytesList fields len

-- Digest equality helper on 32-byte digests.
def DigestEq (d₁ d₂ : Digest32) : Prop :=
  ∀ i < 32, d₁ i = d₂ i

-- Generic prefix separation lemma: two lists whose elements differ at some common index
-- cannot be equal.
theorem list_ne_of_prefix_diff {xs ys a b : List Nat} (k : Nat)
    (hx : k < xs.length) (hy : k < ys.length)
    (hne : xs[k]'hx ≠ ys[k]'hy) :
    xs ++ a ≠ ys ++ b := by
  intro heq
  have hk := congrArg (fun l => l[k]?) heq
  dsimp only [] at hk
  have h1 : (xs ++ a)[k]? = some (xs[k]'hx) := by
    rw [List.getElem?_append_left hx, List.getElem?_eq_getElem hx]
  have h2 : (ys ++ b)[k]? = some (ys[k]'hy) := by
    rw [List.getElem?_append_left hy, List.getElem?_eq_getElem hy]
  rw [h1, h2] at hk
  exact hne (Option.some.inj hk)

-- Explicit Keccak-256 collision witness: two distinct byte inputs producing the same 32-byte output.
def KeccakCollision (m₁ m₂ : List Nat) : Prop :=
  m₁ ≠ m₂ ∧ DigestEq (keccak256 m₁) (keccak256 m₂)

-- L7 (Core): Unconditional coin vs. data commitment input inequality.
-- Byte 7 of `tagCoinCommitment` is `'c'` (99) while byte 7 of `tagDataCommitment` is `'d'` (100).
theorem coinCommitmentInput_ne_dataCommitmentInput (fp_c vWord fp_d : Nat → Nat) :
    coinCommitmentInput fp_c vWord ≠ dataCommitmentInput fp_d := by
  unfold coinCommitmentInput dataCommitmentInput
  simp only [List.append_assoc]
  exact list_ne_of_prefix_diff 7 (by decide) (by decide) (by decide)

-- L7 (Main): Opening the same commitment digest as both a coin commitment and a data commitment
-- unconditionally produces a concrete Keccak-256 collision (two distinct tagged outer inputs
-- with identical 32-byte output).
theorem L7_crossType_disjoint
    {c : Digest32} {fp_c vWord fp_d : Nat → Nat}
    (hcoin : DigestEq (keccak256 (coinCommitmentInput fp_c vWord)) c)
    (hdata : DigestEq (keccak256 (dataCommitmentInput fp_d)) c) :
    KeccakCollision (coinCommitmentInput fp_c vWord) (dataCommitmentInput fp_d) := by
  refine ⟨coinCommitmentInput_ne_dataCommitmentInput fp_c vWord fp_d, ?_⟩
  intro i hi
  rw [hcoin i hi, hdata i hi]

-- Unconditional domain separation for fingerprints (coin vs. data).
theorem coinFingerprint_ne_dataFingerprint (u₁ r₁ b₁ s₁ rl₁ u₂ r₂ b₂ s₂ cf rl₂ : Nat → Nat) :
    coinFingerprintInput u₁ r₁ b₁ s₁ rl₁ ≠ dataFingerprintInput u₂ r₂ b₂ s₂ cf rl₂ := by
  unfold coinFingerprintInput dataFingerprintInput
  simp only [List.append_assoc]
  exact list_ne_of_prefix_diff 7 (by decide) (by decide) (by decide)

-- Unconditional domain separation for markers (coin vs. data).
theorem coinMarker_ne_dataMarker (r₁ b₁ s₁ r₂ b₂ s₂ : Nat → Nat) :
    coinMarkerInput r₁ b₁ s₁ ≠ dataMarkerInput r₂ b₂ s₂ := by
  unfold coinMarkerInput dataMarkerInput
  simp only [List.append_assoc]
  exact list_ne_of_prefix_diff 7 (by decide) (by decide) (by decide)

-- Unconditional domain separation for Merkle tree internal nodes:
-- coin tree vs. data tree vs. data marker-set tree.
theorem coinTreeNode_ne_dataTreeNode (l₁ l₂ : Nat) (a₁ b₁ a₂ b₂ : Digest32) :
    tagCoinTreeNode ++ ([l₁] ++ bytesList a₁ 32 ++ bytesList b₁ 32) ≠
    tagDataTreeNode ++ ([l₂] ++ bytesList a₂ 32 ++ bytesList b₂ 32) :=
  list_ne_of_prefix_diff 7 (by decide) (by decide) (by decide)

theorem coinTreeNode_ne_markerSetNode (l₁ l₂ : Nat) (a₁ b₁ a₂ b₂ : Digest32) :
    tagCoinTreeNode ++ ([l₁] ++ bytesList a₁ 32 ++ bytesList b₁ 32) ≠
    tagDataMarkerSetNode ++ ([l₂] ++ bytesList a₂ 32 ++ bytesList b₂ 32) :=
  list_ne_of_prefix_diff 0 (by decide) (by decide) (by decide)

theorem dataTreeNode_ne_markerSetNode (l₁ l₂ : Nat) (a₁ b₁ a₂ b₂ : Digest32) :
    tagDataTreeNode ++ ([l₁] ++ bytesList a₁ 32 ++ bytesList b₁ 32) ≠
    tagDataMarkerSetNode ++ ([l₂] ++ bytesList a₂ 32 ++ bytesList b₂ 32) :=
  list_ne_of_prefix_diff 0 (by decide) (by decide) (by decide)

-- DataReveal vs. DataRevoke purpose separation on the shared `data-reveal-binding/v1` tag:
-- byte 46 of `fields` (`purpose = 2` vs. `purpose = 3`) separates reveal and revoke bindings.
theorem dataReveal_ne_dataRevoke_binding {f₁ f₂ : Nat → Nat}
    (hp₁ : f₁ dataReveal_off_purpose = purposeReveal)
    (hp₂ : f₂ dataReveal_off_purpose = purposeRevoke) :
    bindingInput tagDataRevealBinding f₁ 239 ≠ bindingInput tagDataRevealBinding f₂ 239 := by
  intro heq
  have hidx := congrArg (fun l => l[tagDataRevealBinding.length + dataReveal_off_purpose]?) heq
  dsimp only [] at hidx
  have hoff : dataReveal_off_purpose = 46 := rfl
  have h1 : (bindingInput tagDataRevealBinding f₁ 239)[tagDataRevealBinding.length + dataReveal_off_purpose]? =
      some (f₁ dataReveal_off_purpose) := by
    unfold bindingInput
    rw [List.getElem?_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem (by simp [bytesList, hoff]), bytesList_getElem _ _ _ (by omega)]
  have h2 : (bindingInput tagDataRevealBinding f₂ 239)[tagDataRevealBinding.length + dataReveal_off_purpose]? =
      some (f₂ dataReveal_off_purpose) := by
    unfold bindingInput
    rw [List.getElem?_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem (by simp [bytesList, hoff]), bytesList_getElem _ _ _ (by omega)]
  rw [h1, h2, hp₁, hp₂] at hidx
  have : purposeReveal = purposeRevoke := Option.some.inj hidx
  revert this; decide

-- Pairwise binding tag separation across all 7 statements (length-prefixed domain tags
-- are pairwise distinct at a byte within the shorter tag, so no binding tag is a prefix
-- of another and no two distinct statement binding preimages can ever be equal).
def allBindingTags : List (List Nat) := [
  tagCoinRevealBinding,
  tagCoinRevealBindingV2,
  tagDataRevealBinding,
  tagHoldBinding,
  tagPolicyRevealBindingV1,
  tagActionBindingV1,
  tagPreimageBindingV1
]

def prefixDisjoint (a b : List Nat) : Bool :=
  (List.range (min a.length b.length)).any (fun k => a[k]?.getD 0 != b[k]?.getD 0)

theorem all7_bindingTags_pairwise_disjoint :
    (List.range allBindingTags.length).all (fun i =>
      (List.range allBindingTags.length).all (fun j =>
        i == j || prefixDisjoint (allBindingTags[i]?.getD []) (allBindingTags[j]?.getD []))) = true := by
  decide

theorem bindingInput_ne_of_prefixDisjoint {t₁ t₂ : List Nat} {f₁ f₂ : Nat → Nat} {n₁ n₂ : Nat}
    (hdisj : prefixDisjoint t₁ t₂ = true) :
    bindingInput t₁ f₁ n₁ ≠ bindingInput t₂ f₂ n₂ := by
  unfold prefixDisjoint at hdisj
  rw [List.any_eq_true] at hdisj
  obtain ⟨k, hk_mem, hne_b⟩ := hdisj
  rw [List.mem_range] at hk_mem
  have hk1 : k < t₁.length := Nat.lt_of_lt_of_le hk_mem (Nat.min_le_left _ _)
  have hk2 : k < t₂.length := Nat.lt_of_lt_of_le hk_mem (Nat.min_le_right _ _)
  simp only [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2, Option.getD_some, bne_iff_ne] at hne_b
  exact list_ne_of_prefix_diff k hk1 hk2 hne_b

-- Every domain tag across all 19 Ghost hash domains (commitments, fingerprints, markers,
-- tree nodes, policies, bindings) is pairwise prefix-disjoint.
def allDomainTags : List (List Nat) := [
  tagCoinCommitment, tagDataCommitment,
  tagCoinFingerprintV2, tagDataFingerprintV2,
  tagCoinMarkerV2, tagDataMarkerV2,
  tagCoinTreeNode, tagDataTreeNode,
  tagEmptyLeaf,
  tagCoinRevealBinding, tagCoinRevealBindingV2,
  tagRevealPolicyV2, tagPolicyOverrideV1,
  tagPolicyRevealBindingV1, tagActionBindingV1, tagPreimageBindingV1,
  tagPolicyActionV1, tagPolicyPreimageV1,
  tagDataRevealBinding, tagHoldBinding,
  tagDataMarkerSetLeaf, tagDataMarkerSetNode
]

theorem all22_domainTags_pairwise_disjoint :
    (List.range allDomainTags.length).all (fun i =>
      (List.range allDomainTags.length).all (fun j =>
        i == j || prefixDisjoint (allDomainTags[i]?.getD []) (allDomainTags[j]?.getD []))) = true := by
  decide

end Ghost.Circuits

#print axioms Ghost.Circuits.coinCommitmentInput_ne_dataCommitmentInput
#print axioms Ghost.Circuits.L7_crossType_disjoint
#print axioms Ghost.Circuits.coinFingerprint_ne_dataFingerprint
#print axioms Ghost.Circuits.coinMarker_ne_dataMarker
#print axioms Ghost.Circuits.coinTreeNode_ne_dataTreeNode
#print axioms Ghost.Circuits.coinTreeNode_ne_markerSetNode
#print axioms Ghost.Circuits.dataTreeNode_ne_markerSetNode
#print axioms Ghost.Circuits.dataReveal_ne_dataRevoke_binding
#print axioms Ghost.Circuits.all7_bindingTags_pairwise_disjoint
#print axioms Ghost.Circuits.bindingInput_ne_of_prefixDisjoint
#print axioms Ghost.Circuits.all22_domainTags_pairwise_disjoint
