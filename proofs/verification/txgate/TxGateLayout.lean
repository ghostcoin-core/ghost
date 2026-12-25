-- Projected from selected node AST by project.go.
-- Statement checker fail-closed case: errors.Is(verr, ghostpriv.ErrNoVerifier), errors.Is(verr, ghostpriv.ErrStatementUnsupported), errors.Is(verr, ghostpriv.ErrVerifierPanic)
namespace Ghost.TxGate

def nodeLegacyTxType : Nat := 0x00
def nodeAccessListTxType : Nat := 0x01
def nodeDynamicFeeTxType : Nat := 0x02
def nodeBlobTxType : Nat := 0x03
def nodeSetCodeTxType : Nat := 0x04
def nodeGhostRevealTxType : Nat := 0x50
def nodeGhostDataRevealTxType : Nat := 0x51
def nodeGhostAccountTxType : Nat := 0x52
def nodeGhostPolicyRevealTxType : Nat := 0x53
def nodeGhostPolicyActionTxType : Nat := 0x54
def nodeGhostBundleTxType : Nat := 0x55
def nodeGhostPublicRootTxType : Nat := 0x56
def nodeGhostBindingTxType : Nat := 0x57
def nodeGhostDirectRevealTxType : Nat := 0x58
def nodeAdmittedTxTypes : List Nat := [0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57]
def nodeSecp256k1TxTypes : List Nat := [0x00, 0x01, 0x02, 0x03, 0x04]
def nodeRevealTxTypes : List Nat := [0x50, 0x51, 0x53, 0x54]
def nodeDecodedTypedTxTypes : List Nat := [0x01, 0x02, 0x03, 0x50, 0x51, 0x53, 0x54, 0x55, 0x56, 0x52, 0x57, 0x58]
def nodeCheckTxTypeDefaultRefuses : Bool := true

def nodeGhostSchemeMLDSA44 : Nat := 0x0001
def nodeGhostSchemeSLHDSA : Nat := 0x0002
def nodeGhostSchemeMLDSA44Rescue : Nat := 0x0003
def nodeGhostSchemeSLHDSARescue : Nat := 0x0004
def nodeAccountSchemes : List Nat := [0x0001, 0x0002, 0x0003, 0x0004]
def nodeRescueCanonicalTarget : Nat := 0x0003
def nodeGhostMLDSA44PublicKeySize : Nat := 1312
def nodeGhostMLDSA44SignatureSize : Nat := 2420
def nodeGhostSLHDSAPublicKeySize : Nat := 32
def nodeGhostSLHDSASignatureSize : Nat := 7856
def nodeGhostRescuePublicKeySize : Nat := 1344
def nodeAccountTxSigByteGas : Nat := 16
def nodeAccountTxVerifyGasMLDSA44 : Nat := 3000
def nodeAccountTxVerifyGasSLHDSA : Nat := 12000
def nodeSigVerifyWordGas : Nat := 4
def nodeGhostAccountAddressTag : List Nat := [103, 104, 111, 115, 116, 47, 97, 99, 99, 111, 117, 110, 116, 45, 97, 100, 100, 114, 101, 115, 115, 47, 118, 49]
def nodeGhostAccountTxTag : List Nat := [103, 104, 111, 115, 116, 47, 97, 99, 99, 111, 117, 110, 116, 45, 116, 120, 47, 118, 49]
def nodeGhostAccountTxContext : List Nat := [103, 104, 111, 115, 116, 47, 116, 120, 47, 118, 49]
def nodeGhostAccountKeyTag : List Nat := [103, 104, 111, 115, 116, 47, 97, 99, 99, 111, 117, 110, 116, 45, 107, 101, 121, 47, 118, 49]
def nodeGhostBindingTxTag : List Nat := [103, 104, 111, 115, 116, 47, 98, 105, 110, 100, 105, 110, 103, 45, 116, 120, 47, 118, 49]
def nodeSignatureVerifyTxContextPrefix : List Nat := [103, 104, 111, 115, 116, 47, 116, 120, 47]
def nodeTagRevealBinding : List Nat := [103, 104, 111, 115, 116, 47, 99, 111, 105, 110, 45, 114, 101, 118, 101, 97, 108, 45, 98, 105, 110, 100, 105, 110, 103, 47, 118, 50]
def nodeTagRevealBindingV1 : List Nat := [103, 104, 111, 115, 116, 47, 99, 111, 105, 110, 45, 114, 101, 118, 101, 97, 108, 45, 98, 105, 110, 100, 105, 110, 103, 47, 118, 49]
def nodeGhostSystemPrefix : List Nat := [103, 104, 111, 115, 116]

def nodeGhostRevealV1PayloadSize : Nat := 1638746
def nodeGhostRevealV1EnvelopeSize : Nat := 1638747
def nodeGhostRevealV1Gas : Nat := 26333252
def nodeGhostRevealPayloadSize : Nat := 1638986
def nodeGhostRevealEnvelopeSize : Nat := 1638987
def nodeGhostRevealGas : Nat := 26614792
def nodeRevealNoteSize : Nat := 156
def nodeNoteSize : Nat := 380
def nodeLookupTagSize : Nat := 16
def nodeProofSize : Nat := 1638400
def nodeRevealHeadSize : Nat := 190
def nodeRevealVersionV1 : Nat := 1
def nodeRevealVersion : Nat := 2

def nodeSignatureVerifyAddress : Nat := 0x51
def nodeEscrowNativeAddress : Nat := 0x60
def nodeStatementCheckerAddress : Nat := 0x61
def nodePolicyFactoryAddress : Nat := 0x62
def nodePolicyRegistryAccount : Nat := 0x67686f7374000000000000000000000000000009
def nodeEscrowAccount : Nat := 0x67686f7374000000000000000000000000000008
def nodeActionCallerAddress : Nat := 0x67686f737400000000000000000000000000000a
def nodeCommitEntryAddress : Nat := 0x67686f7374000000000000000000000000000005
def nodePrivTotalsAccount : Nat := 0x67686f7374000000000000000000000000000006
def nodeDataCommitEntryAddress : Nat := 0x67686f7374000000000000000000000000000007
def nodeGhostKeyRegistryAccount : Nat := 0x67686f737400000000000000000000000000000b
def nodeSigVerifyAcceptedSchemes : List Nat := [0x0001]
def nodeStatementPreimage : Nat := 6
def nodePreimageVersion : Nat := 1
def nodePurposePreimage : Nat := 7
def nodePreimageContextSize : Nat := 64
def nodeActionProofSize : Nat := 1411072
def nodePreimageInputSize : Nat := 1411169
def nodePreimageVerifyGas : Nat := 430000
def nodeStatementCheckerWordGas : Nat := 3
def nodePolicyRegistryGas : Nat := 40000
def nodeCheckerGasBeforeVerify : Bool := true
def nodePanicBranchFailClosed : Bool := true
def nodePanicStickyGuard : Bool := true
def nodePanicZeroGasLeft : Bool := true
def nodePanicEmptyReturn : Bool := true
def nodePreimageWrapsPanic : Bool := true
def nodeUnverifiableSentinels : Nat := 3

def nodeFrozenOpcodes : List Nat := [0x31, 0x47, 0xf2, 0xf4, 0xf0, 0xf5, 0xff, 0x49, 0x4a]
def nodeConstructorOpcodes : List Nat := [0x32, 0x3a, 0x5a, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x48, 0x3b, 0x3c, 0x3f, 0xf1, 0xfa]
def codeCALL : Nat := 0xf1
def codeCALLCODE : Nat := 0xf2
def codeDELEGATECALL : Nat := 0xf4
def codeSTATICCALL : Nat := 0xfa
def codeCREATE : Nat := 0xf0
def codeCREATE2 : Nat := 0xf5
def codeSELFDESTRUCT : Nat := 0xff

end Ghost.TxGate
