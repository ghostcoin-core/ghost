-- Generated from the pinned proof library and node sources.
namespace Ghost.FfiBounds

def statusAccepted : Nat := 0
def statusRejected : Nat := 1
def statusMalformedInput : Nat := 2
def statusBadArgument : Nat := 3
def statusPanicked : Nat := 4

def chainParamsBytes : Nat := 42
def coinRevealBytes : Nat := 368
def coinRevealV2Bytes : Nat := 576
def dataRevealBytes : Nat := 193
def holdContextBytes : Nat := 162
def policyRevealBytes : Nat := 720
def actionStatementBytes : Nat := 228
def preimageContextBytes : Nat := 64
def preimageStatementBytes : Nat := 116
def rootKeyBytes : Nat := 124
def rootKeyBundle : Nat := 1
def rootKeyPublic : Nat := 2
def rootBindingBytes : Nat := 11
def revealPublicBytes : Nat := 655
def publicTxBytes : Nat := 84

def proofMaxBytes : Nat := 2097152
def proofFieldBytes : Nat := 1638400
def actionProofBytes : Nat := 1411072
def revealV2PayloadBytes : Nat := 1638986
def revealV2EnvelopeBytes : Nat := 1638987
def revealV1PayloadBytes : Nat := 1638746
def revealV1EnvelopeBytes : Nat := 1638747
def dataRevealPayloadBytes : Nat := 1638746
def dataRevealEnvelopeBytes : Nat := 1638747
def policyRevealPayloadBytes : Nat := 1639130
def policyRevealEnvelopeBytes : Nat := 1639131
def actionPayloadBytes : Nat := 1412220
def actionEnvelopeBytes : Nat := 1412221
def actionCalldataBytes : Nat := 1024
def preimageInputBytes : Nat := 1411169
def bundleFixedBytes : Nat := 1638412
def bundleBodyBytes : Nat := 586
def bundleMaxReveals : Nat := 1408
def publicRootFixedBytes : Nat := 1638412
def noteBytes : Nat := 380
def revealNoteBytes : Nat := 156
def remainderTagBytes : Nat := 16
def maxTraceHeight : Nat := 2048
def maxTraceWidth : Nat := 3890

def starkMaxSeqs : Nat := 32768
def starkMaxSeqLen : Nat := 16384
def starkMaxElems : Nat := 1500000
def starkMaxDepth : Nat := 24
def layerMaxSeqs : Nat := 65536
def layerMaxSeqLen : Nat := 16384
def layerMaxElems : Nat := 2000000
def layerMaxDepth : Nat := 24

def maxKeyLogBlowup : Nat := 8
def maxKeyQueries : Nat := 256
def maxKeyLanes : Nat := 64
def rootKeyCacheCap : Nat := 16
def rootKeyWords : Nat := 31
def babyBearOrder : Nat := 2013265921
def releaseTreeDepth : Nat := 32
def test14TreeDepth : Nat := 14
def checkedCFunctions : Nat := 11

def bundleKeyLen : Nat := 124
def publicKeyLen : Nat := 124
def bundleKeyPathWord : Nat := 1
def publicKeyPathWord : Nat := 2
def bundleKeyDigest : List Nat := [182, 198, 243, 17, 140, 28, 29, 96, 31, 77, 77, 55, 176, 112, 218, 191, 203, 43, 254, 192, 92, 86, 101, 96, 138, 231, 31, 18, 143, 193, 70, 207]
def publicKeyDigest : List Nat := [208, 4, 146, 176, 94, 69, 19, 174, 215, 139, 32, 164, 41, 29, 38, 150, 188, 142, 17, 39, 146, 73, 12, 63, 66, 63, 57, 143, 42, 90, 147, 245]

end Ghost.FfiBounds
