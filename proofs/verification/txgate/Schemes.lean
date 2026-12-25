import TxGateLayout

namespace Ghost.TxGate

def schemeSizes (s : Nat) : Option (Nat × Nat) :=
  if s == nodeGhostSchemeMLDSA44 then
    some (nodeGhostMLDSA44PublicKeySize, nodeGhostMLDSA44SignatureSize)
  else if s == nodeGhostSchemeSLHDSA then
    some (nodeGhostSLHDSAPublicKeySize, nodeGhostSLHDSASignatureSize)
  else if s == nodeGhostSchemeMLDSA44Rescue then
    some (nodeGhostRescuePublicKeySize, nodeGhostMLDSA44SignatureSize)
  else if s == nodeGhostSchemeSLHDSARescue then
    some (nodeGhostRescuePublicKeySize, nodeGhostSLHDSASignatureSize)
  else none

def schemeOfSizes (pk sig : Nat) : Option Nat :=
  if pk == nodeGhostMLDSA44PublicKeySize && sig == nodeGhostMLDSA44SignatureSize then
    some nodeGhostSchemeMLDSA44
  else if pk == nodeGhostSLHDSAPublicKeySize && sig == nodeGhostSLHDSASignatureSize then
    some nodeGhostSchemeSLHDSA
  else if pk == nodeGhostRescuePublicKeySize && sig == nodeGhostMLDSA44SignatureSize then
    some nodeGhostSchemeMLDSA44Rescue
  else if pk == nodeGhostRescuePublicKeySize && sig == nodeGhostSLHDSASignatureSize then
    some nodeGhostSchemeSLHDSARescue
  else none

def accountTxVerifyGas (s : Nat) : Nat :=
  if s == nodeGhostSchemeMLDSA44 || s == nodeGhostSchemeMLDSA44Rescue then
    nodeAccountTxVerifyGasMLDSA44
  else if s == nodeGhostSchemeSLHDSA || s == nodeGhostSchemeSLHDSARescue then
    nodeAccountTxVerifyGasSLHDSA
  else 0

def accountTxExtraGas (s : Nat) : Option Nat :=
  match schemeSizes s with
  | none => none
  | some (pk, sig) =>
    let v := accountTxVerifyGas s
    if v == 0 then none
    else some (nodeAccountTxSigByteGas * (2 + pk + sig) + v)

def bindingExtraGas (s : Nat) : Option Nat :=
  match schemeSizes s with
  | none => none
  | some (pk, _) =>
    if accountTxVerifyGas s == 0 then none
    else some (nodeAccountTxSigByteGas * (2 + pk))

def canonicalScheme (s : Nat) : Nat :=
  if s == nodeGhostSchemeSLHDSARescue then nodeRescueCanonicalTarget else s

def schemeBytes (s : Nat) : List Nat :=
  [s / 256, s % 256]

def taggedPreimage (tag body : List Nat) : List Nat :=
  tag.length :: (tag ++ body)

def addressPreimage (s : Nat) (pk : List Nat) : List Nat :=
  taggedPreimage nodeGhostAccountAddressTag (schemeBytes (canonicalScheme s) ++ pk)

def keyIdentityPreimage (s : Nat) (pk : List Nat) : List Nat :=
  taggedPreimage nodeGhostAccountKeyTag (schemeBytes (canonicalScheme s) ++ pk)

def mlRescueSunset (sunset : Option Nat) (height : Nat) : Bool :=
  match sunset with
  | none => false
  | some h => decide (h ≤ height)

def schemeAdmittedAt (sunset : Option Nat) (height s : Nat) : Bool :=
  (schemeSizes s).isSome && decide (accountTxVerifyGas s > 0) &&
    !(s == nodeGhostSchemeMLDSA44Rescue && mlRescueSunset sunset height)

def accountSigHashPreimage (genesis unsignedHash : List Nat) : List Nat :=
  taggedPreimage nodeGhostAccountTxTag (nodeGhostAccountTxType :: (genesis ++ unsignedHash))

def bindingTxHashPreimage (genesis account unboundHash : List Nat) : List Nat :=
  taggedPreimage nodeGhostBindingTxTag
    (nodeGhostBindingTxType :: (genesis ++ account ++ unboundHash))

inductive RevealLayout where
  | v1
  | v2
deriving DecidableEq, Repr

def decodeReveal (envLen ver : Nat) (tagZero : Bool) : Option RevealLayout :=
  if envLen == nodeGhostRevealV1EnvelopeSize then
    if ver == nodeRevealVersionV1 then some .v1 else none
  else if envLen == nodeGhostRevealEnvelopeSize then
    if ver == nodeRevealVersion && !tagZero then some .v2 else none
  else none

def revealGas (payloadLen : Nat) : Nat :=
  if payloadLen == nodeGhostRevealV1PayloadSize then nodeGhostRevealV1Gas else nodeGhostRevealGas

theorem schemeLayout :
    nodeAccountSchemes = [0x0001, 0x0002, 0x0003, 0x0004] ∧
    nodeRescueCanonicalTarget = nodeGhostSchemeMLDSA44Rescue := by
  decide

theorem schemeSizesIff (s : Nat) :
    (schemeSizes s).isSome = true ↔
      s = nodeGhostSchemeMLDSA44 ∨ s = nodeGhostSchemeSLHDSA ∨
      s = nodeGhostSchemeMLDSA44Rescue ∨ s = nodeGhostSchemeSLHDSARescue := by
  unfold schemeSizes
  simp only [nodeGhostSchemeMLDSA44, nodeGhostSchemeSLHDSA,
    nodeGhostSchemeMLDSA44Rescue, nodeGhostSchemeSLHDSARescue]
  repeat (split <;> simp_all)

theorem schemeSizesBijection (s pk sig : Nat) :
    schemeSizes s = some (pk, sig) ↔ schemeOfSizes pk sig = some s := by
  unfold schemeSizes schemeOfSizes
  simp only [nodeGhostSchemeMLDSA44, nodeGhostSchemeSLHDSA,
    nodeGhostSchemeMLDSA44Rescue, nodeGhostSchemeSLHDSARescue,
    nodeGhostMLDSA44PublicKeySize, nodeGhostMLDSA44SignatureSize,
    nodeGhostSLHDSAPublicKeySize, nodeGhostSLHDSASignatureSize,
    nodeGhostRescuePublicKeySize]
  constructor
  · intro h
    repeat (split at h; · cases h; simp_all)
    cases h
  · intro h
    repeat (split at h; · cases h; simp_all)
    cases h

theorem schemeSizesInjective (s₁ s₂ : Nat) (p : Nat × Nat)
    (h₁ : schemeSizes s₁ = some p) (h₂ : schemeSizes s₂ = some p) :
    s₁ = s₂ := by
  obtain ⟨pk, sig⟩ := p
  have eq₁ := (schemeSizesBijection s₁ pk sig).mp h₁
  have eq₂ := (schemeSizesBijection s₂ pk sig).mp h₂
  rw [eq₁] at eq₂
  exact Option.some.inj eq₂

theorem rescuePubKeyPartition :
    nodeGhostRescuePublicKeySize =
      nodeGhostMLDSA44PublicKeySize + nodeGhostSLHDSAPublicKeySize ∧
    0 < nodeGhostMLDSA44PublicKeySize ∧ 0 < nodeGhostSLHDSAPublicKeySize := by
  decide

theorem verifyGasAligned (s : Nat) :
    accountTxVerifyGas s > 0 ↔ (schemeSizes s).isSome = true := by
  rw [schemeSizesIff]
  unfold accountTxVerifyGas
  simp only [nodeGhostSchemeMLDSA44, nodeGhostSchemeSLHDSA,
    nodeGhostSchemeMLDSA44Rescue, nodeGhostSchemeSLHDSARescue,
    nodeAccountTxVerifyGasMLDSA44, nodeAccountTxVerifyGasSLHDSA]
  split
  · rename_i h; simp at h; omega
  · split
    · rename_i h1 h2; simp at h2; omega
    · rename_i h1 h2; simp at h1 h2; omega

theorem bindingCheaperThanAccount (s gAcc gBind : Nat)
    (hAcc : accountTxExtraGas s = some gAcc) (hBind : bindingExtraGas s = some gBind) :
    gBind < gAcc := by
  have hSome : (schemeSizes s).isSome = true := by
    unfold accountTxExtraGas at hAcc
    cases hs : schemeSizes s with
    | none => simp [hs] at hAcc
    | some _ => rfl
  rcases (schemeSizesIff s).mp hSome with rfl | rfl | rfl | rfl
  · simp [accountTxExtraGas, bindingExtraGas, schemeSizes, accountTxVerifyGas,
      nodeGhostSchemeMLDSA44, nodeGhostSchemeMLDSA44Rescue,
      nodeGhostMLDSA44PublicKeySize, nodeGhostMLDSA44SignatureSize,
      nodeAccountTxSigByteGas, nodeAccountTxVerifyGasMLDSA44] at hAcc hBind
    omega
  · simp [accountTxExtraGas, bindingExtraGas, schemeSizes, accountTxVerifyGas,
      nodeGhostSchemeMLDSA44, nodeGhostSchemeSLHDSA, nodeGhostSchemeMLDSA44Rescue,
      nodeGhostSchemeSLHDSARescue, nodeGhostSLHDSAPublicKeySize,
      nodeGhostSLHDSASignatureSize, nodeAccountTxSigByteGas,
      nodeAccountTxVerifyGasSLHDSA] at hAcc hBind
    omega
  · simp [accountTxExtraGas, bindingExtraGas, schemeSizes, accountTxVerifyGas,
      nodeGhostSchemeMLDSA44, nodeGhostSchemeSLHDSA, nodeGhostSchemeMLDSA44Rescue,
      nodeGhostRescuePublicKeySize, nodeGhostMLDSA44SignatureSize,
      nodeAccountTxSigByteGas, nodeAccountTxVerifyGasMLDSA44] at hAcc hBind
    omega
  · simp [accountTxExtraGas, bindingExtraGas, schemeSizes, accountTxVerifyGas,
      nodeGhostSchemeMLDSA44, nodeGhostSchemeSLHDSA, nodeGhostSchemeMLDSA44Rescue,
      nodeGhostSchemeSLHDSARescue, nodeGhostRescuePublicKeySize,
      nodeGhostSLHDSASignatureSize, nodeAccountTxSigByteGas,
      nodeAccountTxVerifyGasSLHDSA] at hAcc hBind
    omega

theorem rescueNormalize :
    canonicalScheme nodeGhostSchemeMLDSA44Rescue = nodeGhostSchemeMLDSA44Rescue ∧
    canonicalScheme nodeGhostSchemeSLHDSARescue = nodeGhostSchemeMLDSA44Rescue := by
  decide

theorem canonicalIdempotent (s : Nat) :
    canonicalScheme (canonicalScheme s) = canonicalScheme s := by
  unfold canonicalScheme
  simp only [nodeGhostSchemeSLHDSARescue, nodeRescueCanonicalTarget]
  split <;> simp [*]

theorem rescueSameIdentity (pk : List Nat) :
    addressPreimage nodeGhostSchemeMLDSA44Rescue pk =
      addressPreimage nodeGhostSchemeSLHDSARescue pk ∧
    keyIdentityPreimage nodeGhostSchemeMLDSA44Rescue pk =
      keyIdentityPreimage nodeGhostSchemeSLHDSARescue pk := by
  simp [addressPreimage, keyIdentityPreimage, canonicalScheme,
    nodeGhostSchemeMLDSA44Rescue, nodeGhostSchemeSLHDSARescue, nodeRescueCanonicalTarget]

theorem distinctCanonicalAddresses (pk₁ pk₂ : List Nat) :
    addressPreimage nodeGhostSchemeMLDSA44 pk₁ ≠
      addressPreimage nodeGhostSchemeSLHDSA pk₂ ∧
    addressPreimage nodeGhostSchemeMLDSA44 pk₁ ≠
      addressPreimage nodeGhostSchemeMLDSA44Rescue pk₂ ∧
    addressPreimage nodeGhostSchemeSLHDSA pk₁ ≠
      addressPreimage nodeGhostSchemeMLDSA44Rescue pk₂ := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp [addressPreimage, taggedPreimage, canonicalScheme, schemeBytes,
      nodeGhostAccountAddressTag, nodeGhostSchemeMLDSA44, nodeGhostSchemeSLHDSA,
      nodeGhostSchemeSLHDSARescue] at h
  · intro h
    simp [addressPreimage, taggedPreimage, canonicalScheme, schemeBytes,
      nodeGhostAccountAddressTag, nodeGhostSchemeMLDSA44, nodeGhostSchemeMLDSA44Rescue,
      nodeGhostSchemeSLHDSARescue] at h
  · intro h
    simp [addressPreimage, taggedPreimage, canonicalScheme, schemeBytes,
      nodeGhostAccountAddressTag, nodeGhostSchemeSLHDSA, nodeGhostSchemeMLDSA44Rescue,
      nodeGhostSchemeSLHDSARescue] at h

theorem sunsetUnsetAdmitsAllFour (h s : Nat) :
    schemeAdmittedAt none h s = true ↔ (schemeSizes s).isSome = true := by
  unfold schemeAdmittedAt mlRescueSunset
  simp only [Bool.and_false, Bool.not_false, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨h1, _⟩; exact h1
  · intro h1; exact ⟨h1, (verifyGasAligned s).mpr h1⟩

theorem sunsetRefusesMLDSARescue (H h : Nat) (hge : H ≤ h) :
    schemeAdmittedAt (some H) h nodeGhostSchemeMLDSA44Rescue = false := by
  unfold schemeAdmittedAt mlRescueSunset
  simp [hge]

theorem sunsetAdmitsSLHDSARescue (H h : Nat) :
    schemeAdmittedAt (some H) h nodeGhostSchemeSLHDSARescue = true := by
  unfold schemeAdmittedAt mlRescueSunset schemeSizes accountTxVerifyGas
  simp [nodeGhostSchemeSLHDSARescue, nodeGhostSchemeMLDSA44Rescue,
    nodeGhostSchemeMLDSA44, nodeGhostSchemeSLHDSA, nodeAccountTxVerifyGasSLHDSA]

theorem sunsetAdmitsBaseSchemes (sunset : Option Nat) (h : Nat) :
    schemeAdmittedAt sunset h nodeGhostSchemeMLDSA44 = true ∧
    schemeAdmittedAt sunset h nodeGhostSchemeSLHDSA = true := by
  unfold schemeAdmittedAt schemeSizes accountTxVerifyGas
  simp [nodeGhostSchemeMLDSA44, nodeGhostSchemeSLHDSA,
    nodeGhostSchemeMLDSA44Rescue, nodeGhostSchemeSLHDSARescue,
    nodeAccountTxVerifyGasMLDSA44, nodeAccountTxVerifyGasSLHDSA]

theorem beforeSunsetMatchesUnset (H h s : Nat) (hlt : h < H) :
    schemeAdmittedAt (some H) h s = schemeAdmittedAt none h s := by
  have hnot : ¬ (H ≤ h) := Nat.not_le.mpr hlt
  simp [schemeAdmittedAt, mlRescueSunset, hnot]

theorem sunsetMonotone (H h₁ h₂ : Nat) (hle : h₁ ≤ h₂)
    (hs : mlRescueSunset (some H) h₁ = true) :
    mlRescueSunset (some H) h₂ = true := by
  simp only [mlRescueSunset, decide_eq_true_eq] at hs ⊢
  omega

theorem sigHashDomainSeparated (g₁ u₁ g₂ a₂ u₂ : List Nat) :
    accountSigHashPreimage g₁ u₁ ≠ bindingTxHashPreimage g₂ a₂ u₂ := by
  intro h
  simp [accountSigHashPreimage, bindingTxHashPreimage, taggedPreimage,
    nodeGhostAccountTxTag, nodeGhostBindingTxTag] at h

theorem revealV1V2Geometry :
    nodeGhostRevealV1PayloadSize = nodeRevealHeadSize + nodeProofSize + nodeRevealNoteSize ∧
    nodeGhostRevealV1EnvelopeSize = 1 + nodeGhostRevealV1PayloadSize ∧
    nodeGhostRevealV1Gas = 16 * nodeGhostRevealV1EnvelopeSize + 21000 + 92300 ∧
    nodeGhostRevealPayloadSize =
      nodeRevealHeadSize + nodeProofSize + nodeNoteSize + nodeLookupTagSize ∧
    nodeGhostRevealEnvelopeSize = 1 + nodeGhostRevealPayloadSize ∧
    nodeGhostRevealGas = 16 * nodeGhostRevealEnvelopeSize + 21000 + 370000 ∧
    nodeGhostRevealPayloadSize - nodeGhostRevealV1PayloadSize =
      (nodeNoteSize - nodeRevealNoteSize) + nodeLookupTagSize := by
  decide

theorem revealV1V2Disjoint (envLen ver₁ ver₂ : Nat) (t₁ t₂ : Bool)
    (h1 : decodeReveal envLen ver₁ t₁ = some .v1) :
    decodeReveal envLen ver₂ t₂ ≠ some .v2 := by
  unfold decodeReveal at h1 ⊢
  simp only [nodeGhostRevealV1EnvelopeSize, nodeGhostRevealEnvelopeSize] at h1 ⊢
  split at h1
  · rename_i heq
    simp [heq]
  · split at h1
    · split at h1 <;> cases h1
    · cases h1

theorem revealV2RequiresNonZeroTag (envLen ver : Nat) :
    decodeReveal envLen ver true ≠ some .v2 := by
  unfold decodeReveal
  split
  · split <;> intro hc <;> cases hc
  · split
    · simp
    · intro hc; cases hc

theorem revealGasDisjoint :
    revealGas nodeGhostRevealV1PayloadSize = nodeGhostRevealV1Gas ∧
    revealGas nodeGhostRevealPayloadSize = nodeGhostRevealGas ∧
    nodeGhostRevealV1Gas < nodeGhostRevealGas := by
  decide

theorem revealBindingTagsSeparated (b₁ b₂ : List Nat) :
    taggedPreimage nodeTagRevealBindingV1 b₁ ≠ taggedPreimage nodeTagRevealBinding b₂ := by
  intro h
  simp [taggedPreimage, nodeTagRevealBindingV1, nodeTagRevealBinding] at h

end Ghost.TxGate

#print axioms Ghost.TxGate.schemeLayout
#print axioms Ghost.TxGate.schemeSizesIff
#print axioms Ghost.TxGate.schemeSizesBijection
#print axioms Ghost.TxGate.schemeSizesInjective
#print axioms Ghost.TxGate.rescuePubKeyPartition
#print axioms Ghost.TxGate.verifyGasAligned
#print axioms Ghost.TxGate.bindingCheaperThanAccount
#print axioms Ghost.TxGate.rescueNormalize
#print axioms Ghost.TxGate.canonicalIdempotent
#print axioms Ghost.TxGate.rescueSameIdentity
#print axioms Ghost.TxGate.distinctCanonicalAddresses
#print axioms Ghost.TxGate.sunsetUnsetAdmitsAllFour
#print axioms Ghost.TxGate.sunsetRefusesMLDSARescue
#print axioms Ghost.TxGate.sunsetAdmitsSLHDSARescue
#print axioms Ghost.TxGate.sunsetAdmitsBaseSchemes
#print axioms Ghost.TxGate.beforeSunsetMatchesUnset
#print axioms Ghost.TxGate.sunsetMonotone
#print axioms Ghost.TxGate.sigHashDomainSeparated
#print axioms Ghost.TxGate.revealV1V2Geometry
#print axioms Ghost.TxGate.revealV1V2Disjoint
#print axioms Ghost.TxGate.revealV2RequiresNonZeroTag
#print axioms Ghost.TxGate.revealGasDisjoint
#print axioms Ghost.TxGate.revealBindingTagsSeparated
