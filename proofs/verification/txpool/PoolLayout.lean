-- Generated from pinned node sources by project.go.
-- Do not edit by hand; regenerate via project.py.

namespace Ghost.TxPool

-- Transaction type bytes.
def legacyTxType : Nat := 0
def accessListTxType : Nat := 1
def dynamicFeeTxType : Nat := 2
def blobTxType : Nat := 3
def setCodeTxType : Nat := 4
def ghostRevealTxType : Nat := 80
def ghostDataRevealTxType : Nat := 81
def ghostAccountTxType : Nat := 82
def ghostPolicyRevealTxType : Nat := 83
def ghostPolicyActionTxType : Nat := 84
def ghostBundleTxType : Nat := 85
def ghostPublicRootTxType : Nat := 86
def ghostBindingTxType : Nat := 87
def ghostDirectRevealTxType : Nat := 88

-- Envelope sizes and gas constants.
def ghostRevealEnvelopeSize : Nat := 1638987
def ghostRevealV1EnvelopeSize : Nat := 1638747
def ghostDataRevealEnvelopeSize : Nat := 1638747
def ghostPolicyRevealEnvelopeSize : Nat := 1639131
def ghostPolicyActionEnvelopeSize : Nat := 1412221
def ghostRevealGas : Nat := 26614792
def ghostRevealV1Gas : Nat := 26333252
def ghostDataRevealGas : Nat := 26333252
def ghostPolicyRevealGas : Nat := 26847096
def ghostPolicyActionGas : Nat := 23311536
def ghostBundleHeaderSize : Nat := 12
def ghostBundleProofSize : Nat := 1638400
def ghostBundleBodySize : Nat := 586
def ghostBundleMaxReveals : Nat := 1408
def ghostBundleFixedSize : Nat := 1638412
def ghostBundlePerRevealGas : Nat := 109376
def ghostBindingSize : Nat := 84
def ghostPublicRootHeaderSize : Nat := 12
def ghostPublicRootProofSize : Nat := 1638400
def ghostPublicRootFixedSize : Nat := 1638412
def minBlockGasLimit : Nat := 28000000
def maxBlockGasLimit : Nat := 30000000
def txGas : Nat := 21000
def accountTxSigByteGas : Nat := 16
def ghostMLDSA44PublicKeySize : Nat := 1312
def ghostSLHDSAPublicKeySize : Nat := 32
def ghostRescuePublicKeySize : Nat := 1344
def mldsaBindingTxGas : Nat := 42024
def rescueBindingTxGas : Nat := 42536
def slhBindingTxGas : Nat := 21544
def minBindingTxGas : Nat := 42024

-- GhostPool capacity and peer bounds.
def maxReveals : Nat := 16
def maxBytes : Nat := 26226096
def maxActions : Nat := 8
def maxActionBytes : Nat := 11297768
def maxBundles : Nat := 2
def peerRevealsPerBlock : Nat := 4
def peerMaxInFlight : Nat := 4
def peerMaxHeld : Nat := 4
def peerMaxHeldBytes : Nat := 6556524
def peerMaxFailedProofs : Nat := 3
def maxValidations : Nat := 4
def maxRevalidations : Nat := 3
def maxRejected : Nat := 4096
def maxVerifiedProofs : Nat := 4096
def maxRPCPeers : Nat := 4096
def maxPeerPenalties : Nat := 4096

-- LegacyPool default caps and replacement parameters.
def txSlotSize : Nat := 32768
def txMaxSize : Nat := 131072
def defaultPriceLimit : Nat := 1
def defaultPriceBump : Nat := 10
def defaultAccountSlots : Nat := 16
def defaultGlobalSlots : Nat := 5120
def defaultAccountQueue : Nat := 64
def defaultGlobalQueue : Nat := 1024

-- Proof-carrying 0x52 and statement-checker admission bounds.
def accountTxMaxBytes : Nat := 131072
def proofTxMaxBytes : Nat := 1572864
def proofTxMaxHeld : Nat := 4
def proofPeerBudget : Nat := 4
def proofFailLimit : Nat := 3
def proofCheckSlots : Nat := 2
def proofChecksPerHead : Nat := 16
def proofRPCChecksPerHead : Nat := 4
def proofSenderChecksPerHead : Nat := 2
def proofSenderBarBlocks : Nat := 32
def proofRejectedMemory : Nat := 4096
def preimageVerifyGas : Nat := 430000
def statementCheckerWordGas : Nat := 3
def statementPreimageCode : Nat := 6
def preimageContextSize : Nat := 64
def actionProofSize : Nat := 1411072
def preimageInputSize : Nat := 1411169
def sigVerifyWorkers : Nat := 4
def sigVerifyQueue : Nat := 256
def sigFailureCacheSize : Nat := 4096
def sigPeerBudget : Nat := 50
def sigRPCConnBudget : Nat := 80
def sigRPCBudget : Nat := 800

end Ghost.TxPool
