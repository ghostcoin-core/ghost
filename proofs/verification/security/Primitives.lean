import Advantage
import SecurityPins

namespace Ghost.Security

/-- Explicit cryptographic primitive hardness parameters. Every security
    reduction in this directory takes `CryptoAssumptions` as an explicit
    hypothesis; zero custom axioms are introduced. -/
structure CryptoAssumptions where
  /-- Keccak-256 collision resistance bound. -/
  keccakColl : Adv
  /-- Keccak-256 preimage and second-preimage resistance bound. -/
  keccakPre : Adv
  /-- Tagged SHA3-256 / SHAKE256 PRF / derivation indistinguishability bound. -/
  sha3Prf : Adv
  /-- ChaCha20-Poly1305 nonce-respecting IND-CPA + key-privacy bound. -/
  aeadInd : Adv
  /-- ML-DSA-44 EUF-CMA signature unforgeability bound. -/
  mldsaEuf : Adv
  /-- SLH-DSA-SHAKE-128s EUF-CMA signature unforgeability bound. -/
  slhdsaEuf : Adv
  /-- Standalone STARK knowledge soundness / extraction error. -/
  starkExtract : Adv
  /-- Standalone STARK multi-theorem zero-knowledge distinguishing bound. -/
  starkZk : Adv
  /-- Standalone STARK simulation-extractability error. -/
  starkSimExt : Adv
  /-- Poseidon2 279-bit digest collision resistance bound. -/
  poseidon2Coll : Adv
  /-- Three-layer recursive (batch -> root -> shrink) extraction error. -/
  recExtract : Adv
deriving Repr

/-- Predicate stating that every underlying primitive advantage is strictly
    positive (used to certify that no security term can be silently dropped). -/
structure AllPositive (A : CryptoAssumptions) : Prop where
  keccakCollPos : Adv.zero < A.keccakColl
  keccakPrePos : Adv.zero < A.keccakPre
  sha3PrfPos : Adv.zero < A.sha3Prf
  aeadIndPos : Adv.zero < A.aeadInd
  mldsaEufPos : Adv.zero < A.mldsaEuf
  slhdsaEufPos : Adv.zero < A.slhdsaEuf
  starkExtractPos : Adv.zero < A.starkExtract
  starkZkPos : Adv.zero < A.starkZk
  starkSimExtPos : Adv.zero < A.starkSimExt
  poseidon2CollPos : Adv.zero < A.poseidon2Coll
  recExtractPos : Adv.zero < A.recExtract

/-- Concrete positive sample assumptions (`1 / 2^128` classical baseline,
    `1 / 2^64` extraction/recursive baseline) for arithmetic checks and
    tightness witnesses. -/
def sampleAssumptions : CryptoAssumptions where
  keccakColl := Adv.pow2Inv 128
  keccakPre := Adv.pow2Inv 128
  sha3Prf := Adv.pow2Inv 128
  aeadInd := Adv.pow2Inv 128
  mldsaEuf := Adv.pow2Inv 128
  slhdsaEuf := Adv.pow2Inv 128
  starkExtract := Adv.pow2Inv 80
  starkZk := Adv.pow2Inv 128
  starkSimExt := Adv.pow2Inv 80
  poseidon2Coll := Adv.pow2Inv 139
  recExtract := Adv.pow2Inv 64

theorem sampleAssumptions_positive : AllPositive sampleAssumptions := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (Adv.pos_iff _).mpr (by decide)

/-! ### Tagged hash inputs and constructive collision reductions -/

/-- Domain-separated input to a tagged hash function `K(tag, payload)`. -/
structure TaggedInput where
  tag : String
  payload : List Nat
deriving DecidableEq, Repr

/-- Explicit constructive collision witness for a hash function `H`. -/
structure HashCollision {α β : Type} (H : α → β) : Type where
  left : α
  right : α
  distinct : left ≠ right
  sameHash : H left = H right

/-- Distinct domain separation tags with equal hash outputs yield an explicit
    constructive hash collision, unconditionally. -/
def tagged_distinct_tag_collision {β : Type} (H : TaggedInput → β)
    (x y : TaggedInput) (htag : x.tag ≠ y.tag) (heq : H x = H y) :
    HashCollision H :=
  ⟨x, y, fun hxy => htag (congrArg TaggedInput.tag hxy), heq⟩

/-- Distinct payloads under the same tag with equal hash outputs yield an
    explicit constructive hash collision. -/
def tagged_distinct_payload_collision {β : Type} (H : TaggedInput → β)
    (x y : TaggedInput) (hpay : x.payload ≠ y.payload) (heq : H x = H y) :
    HashCollision H :=
  ⟨x, y, fun hxy => hpay (congrArg TaggedInput.payload hxy), heq⟩

/-! ### Merkle path binding by depth induction -/

/-- Concrete event-decomposition witness for a Merkle tree of depth `d`:
    an extracted leaf reaching an authentic root either occupies a valid
    position in the tree, hits the separately tagged empty leaf (`emptyLeafProb`),
    or collides at one of the `d` internal hash levels (`levelCollProbs`). -/
structure MerklePathAttack (A : CryptoAssumptions) (depth : Nat) where
  nonOccupiedProb : Adv
  emptyLeafProb : Adv
  levelCollProbs : List Adv
  levelCount : levelCollProbs.length = depth
  decompose : nonOccupiedProb ≤ emptyLeafProb + Adv.sum levelCollProbs
  emptyLeafBound : emptyLeafProb ≤ A.keccakColl
  levelBounds : ∀ p ∈ levelCollProbs, p ≤ A.keccakColl

/-- Inductive Merkle path binding + empty-leaf separation bound:
    a forged opening against an authentic `depth`-level tree succeeds with
    probability at most `(depth + 1) * A.keccakColl`.
    - For 32-level coin and data trees: `33 * A.keccakColl`.
    - For 40-level ordered marker-set trees: `41 * A.keccakColl`. -/
theorem merklePathBinding (A : CryptoAssumptions) (depth : Nat)
    (att : MerklePathAttack A depth) :
    att.nonOccupiedProb ≤ Adv.scale (depth + 1) A.keccakColl := by
  have hlevels : Adv.sum att.levelCollProbs ≤ Adv.scale depth A.keccakColl := by
    have hu := Adv.unionBound_uniform (Adv.le_refl (Adv.sum att.levelCollProbs)) att.levelBounds
    rw [att.levelCount] at hu
    exact hu
  have hsum : att.emptyLeafProb + Adv.sum att.levelCollProbs ≤
      A.keccakColl + Adv.scale depth A.keccakColl :=
    Adv.add_le_add att.emptyLeafBound hlevels
  have heq : Adv.eqv (A.keccakColl + Adv.scale depth A.keccakColl)
      (Adv.scale (depth + 1) A.keccakColl) :=
    Adv.eqv_trans (Adv.add_comm_eqv _ _) (Adv.eqv_symm (Adv.scale_succ_eqv depth A.keccakColl))
  exact Adv.le_trans (Adv.le_trans att.decompose hsum) (Adv.le_of_eqv heq)

/-- Specialized 32-level Merkle path binding (`33 * keccakColl`) for coin and
    data commitment trees. -/
theorem merklePathBinding_32 (A : CryptoAssumptions)
    (att : MerklePathAttack A Pins.coinTreeDepth) :
    att.nonOccupiedProb ≤ Adv.scale 33 A.keccakColl :=
  merklePathBinding A Pins.coinTreeDepth att

/-- Specialized 40-level Merkle path binding (`41 * keccakColl`) for the
    ordered spent-marker-set tree. -/
theorem merklePathBinding_40 (A : CryptoAssumptions)
    (att : MerklePathAttack A Pins.markerSetDepth) :
    att.nonOccupiedProb ≤ Adv.scale 41 A.keccakColl :=
  merklePathBinding A Pins.markerSetDepth att

end Ghost.Security

#print axioms Ghost.Security.sampleAssumptions_positive
#print axioms Ghost.Security.tagged_distinct_tag_collision
#print axioms Ghost.Security.tagged_distinct_payload_collision
#print axioms Ghost.Security.merklePathBinding
#print axioms Ghost.Security.merklePathBinding_32
#print axioms Ghost.Security.merklePathBinding_40
