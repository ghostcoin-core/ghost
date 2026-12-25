import TxGateLayout

namespace Ghost.TxGate

inductive TxCheckOutcome where
  | accepted
  | secp256k1Refused
  | unsupportedRefused
deriving DecidableEq, Repr

def admittedTxType (t : Nat) : Bool :=
  nodeAdmittedTxTypes.contains t

def isSecp256k1TxType (t : Nat) : Bool :=
  nodeSecp256k1TxTypes.contains t

def isGhostRevealType (t : Nat) : Bool :=
  nodeRevealTxTypes.contains t

def checkTxType (t : Nat) : TxCheckOutcome :=
  if admittedTxType t then .accepted
  else if isSecp256k1TxType t then .secp256k1Refused
  else .unsupportedRefused

inductive SenderOutcome where
  | accountSigner
  | noSender
  | bindingRootOnly
  | refusedSecp256k1
  | refusedUnsupported
deriving DecidableEq, Repr

def senderRoute (t : Nat) : SenderOutcome :=
  if isGhostRevealType t || t == nodeGhostBundleTxType ||
     t == nodeGhostPublicRootTxType || t == nodeGhostDirectRevealTxType then
    .noSender
  else if t == nodeGhostBindingTxType then
    .bindingRootOnly
  else if t == nodeGhostAccountTxType then
    .accountSigner
  else if isSecp256k1TxType t then
    .refusedSecp256k1
  else
    .refusedUnsupported

inductive ProcessorHandler where
  | reveal
  | policyAction
  | bundle
  | publicRoot
  | binding
  | accountMsg
deriving DecidableEq, Repr

def processorRoute (t : Nat) : Option ProcessorHandler :=
  if !admittedTxType t then none
  else if t == nodeGhostPublicRootTxType then some .publicRoot
  else if t == nodeGhostBindingTxType then some .binding
  else if t == nodeGhostBundleTxType then some .bundle
  else if isGhostRevealType t then
    if t == nodeGhostPolicyActionTxType then some .policyAction else some .reveal
  else some .accountMsg

theorem typeGateLayout :
    nodeAdmittedTxTypes = [0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57] ∧
    nodeSecp256k1TxTypes = [0x00, 0x01, 0x02, 0x03, 0x04] ∧
    nodeCheckTxTypeDefaultRefuses = true := by
  decide

theorem admittedIff (t : Nat) :
    admittedTxType t = true ↔
      t = nodeGhostRevealTxType ∨ t = nodeGhostDataRevealTxType ∨
      t = nodeGhostAccountTxType ∨ t = nodeGhostPolicyRevealTxType ∨
      t = nodeGhostPolicyActionTxType ∨ t = nodeGhostBundleTxType ∨
      t = nodeGhostPublicRootTxType ∨ t = nodeGhostBindingTxType := by
  simp [admittedTxType, nodeAdmittedTxTypes, nodeGhostRevealTxType,
    nodeGhostDataRevealTxType, nodeGhostAccountTxType, nodeGhostPolicyRevealTxType,
    nodeGhostPolicyActionTxType, nodeGhostBundleTxType, nodeGhostPublicRootTxType,
    nodeGhostBindingTxType]

theorem admittedRange (t : Nat) :
    admittedTxType t = true ↔ 0x50 ≤ t ∧ t ≤ 0x57 := by
  rw [admittedIff]
  simp [nodeGhostRevealTxType, nodeGhostDataRevealTxType, nodeGhostAccountTxType,
    nodeGhostPolicyRevealTxType, nodeGhostPolicyActionTxType, nodeGhostBundleTxType,
    nodeGhostPublicRootTxType, nodeGhostBindingTxType]
  omega

theorem admitIffCheckOk (t : Nat) :
    admittedTxType t = true ↔ checkTxType t = .accepted := by
  unfold checkTxType
  by_cases h : admittedTxType t = true
  · simp [h]
  · by_cases hs : isSecp256k1TxType t = true
    · simp [h, hs]
    · simp [h, hs]

theorem secp256k1Refused (t : Nat) (hs : isSecp256k1TxType t = true) :
    checkTxType t = .secp256k1Refused ∧ admittedTxType t = false := by
  have hna : admittedTxType t = false := by
    simp [isSecp256k1TxType, nodeSecp256k1TxTypes] at hs
    simp [admittedTxType, nodeAdmittedTxTypes]
    omega
  simp [checkTxType, hna, hs]

theorem legacyTypesRefused :
    checkTxType nodeLegacyTxType = .secp256k1Refused ∧
    checkTxType nodeAccessListTxType = .secp256k1Refused ∧
    checkTxType nodeDynamicFeeTxType = .secp256k1Refused ∧
    checkTxType nodeBlobTxType = .secp256k1Refused ∧
    checkTxType nodeSetCodeTxType = .secp256k1Refused ∧
    admittedTxType nodeLegacyTxType = false ∧
    admittedTxType nodeAccessListTxType = false ∧
    admittedTxType nodeDynamicFeeTxType = false ∧
    admittedTxType nodeBlobTxType = false ∧
    admittedTxType nodeSetCodeTxType = false := by
  decide

theorem directRevealRefused :
    checkTxType nodeGhostDirectRevealTxType = .unsupportedRefused ∧
    admittedTxType nodeGhostDirectRevealTxType = false ∧
    nodeGhostDirectRevealTxType ∈ nodeDecodedTypedTxTypes := by
  decide

theorem outsideRangeRefused (b : Nat) (_hb : b < 256) (hout : b < 0x50 ∨ 0x57 < b) :
    admittedTxType b = false ∧ checkTxType b ≠ .accepted := by
  have hna : admittedTxType b = false := by
    cases h : admittedTxType b
    · rfl
    · have hr := (admittedRange b).mp h
      omega
  refine ⟨hna, ?_⟩
  intro hok
  have ha := (admitIffCheckOk b).mpr hok
  rw [hna] at ha
  exact Bool.false_ne_true ha

theorem allNonGhostRefused (t : Nat) (hout : t < 0x50 ∨ 0x57 < t) :
    admittedTxType t = false ∧ checkTxType t ≠ .accepted := by
  have hna : admittedTxType t = false := by
    cases h : admittedTxType t
    · rfl
    · have hr := (admittedRange t).mp h
      omega
  refine ⟨hna, ?_⟩
  intro hok
  have ha := (admitIffCheckOk t).mpr hok
  rw [hna] at ha
  exact Bool.false_ne_true ha

theorem distinctNamedTxTypes :
    [nodeLegacyTxType, nodeAccessListTxType, nodeDynamicFeeTxType, nodeBlobTxType,
      nodeSetCodeTxType, nodeGhostRevealTxType, nodeGhostDataRevealTxType,
      nodeGhostAccountTxType, nodeGhostPolicyRevealTxType, nodeGhostPolicyActionTxType,
      nodeGhostBundleTxType, nodeGhostPublicRootTxType, nodeGhostBindingTxType,
      nodeGhostDirectRevealTxType].Nodup := by
  decide

theorem senderOnlyAccountTx (t : Nat) :
    senderRoute t = .accountSigner ↔ t = nodeGhostAccountTxType := by
  unfold senderRoute isGhostRevealType isSecp256k1TxType
  simp [nodeRevealTxTypes, nodeSecp256k1TxTypes, nodeGhostBundleTxType,
    nodeGhostPublicRootTxType, nodeGhostDirectRevealTxType, nodeGhostBindingTxType,
    nodeGhostAccountTxType]
  split
  · constructor
    · intro h; cases h
    · intro h; omega
  · split
    · constructor
      · intro h; cases h
      · intro h; omega
    · split
      · constructor
        · intro _; omega
        · intro _; rfl
      · split
        · constructor
          · intro h; cases h
          · intro h; omega
        · constructor
          · intro h; cases h
          · intro h; omega

theorem noSecp256k1Sender (t : Nat) (hs : isSecp256k1TxType t = true) :
    senderRoute t = .refusedSecp256k1 := by
  simp [isSecp256k1TxType, nodeSecp256k1TxTypes] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide

theorem processorOnlyAdmitted (t : Nat) :
    (processorRoute t).isSome = true ↔ admittedTxType t = true := by
  unfold processorRoute
  cases ha : admittedTxType t
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, iff_true]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · split <;> rfl
          · rfl

end Ghost.TxGate

#print axioms Ghost.TxGate.typeGateLayout
#print axioms Ghost.TxGate.admittedIff
#print axioms Ghost.TxGate.admittedRange
#print axioms Ghost.TxGate.admitIffCheckOk
#print axioms Ghost.TxGate.secp256k1Refused
#print axioms Ghost.TxGate.legacyTypesRefused
#print axioms Ghost.TxGate.directRevealRefused
#print axioms Ghost.TxGate.outsideRangeRefused
#print axioms Ghost.TxGate.allNonGhostRefused
#print axioms Ghost.TxGate.distinctNamedTxTypes
#print axioms Ghost.TxGate.senderOnlyAccountTx
#print axioms Ghost.TxGate.noSecp256k1Sender
#print axioms Ghost.TxGate.processorOnlyAdmitted
