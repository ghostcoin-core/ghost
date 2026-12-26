/- Projected by project.go from the pinned ghost-node sources (ca68b763). -/
namespace Ghost.P2P

-- Quantum-safe transport (p2p/qsconn)
def schemeMLDSA44 : Nat := 1
def publicKeySize : Nat := 1312
def signatureSize : Nat := 2420
def x25519KeySize : Nat := 32
def mlkemEncapsulationKeySize : Nat := 1184
def mlkemCiphertextSize : Nat := 1088
def initMsgSize : Nat := 1216
def respMsgSize : Nat := 1120
def authMsgSize : Nat := 3734

def transcriptTag : String := "ghost/p2p-transcript/v1"
def keyExchangeTag : String := "ghost/p2p-kex/v1"
def handshakeContext : String := "ghost/p2p-handshake/v1"
def nodeIDTag : String := "ghost/node-id/v1"
def recordTag : String := "ghost/node-record/v1"
def recordContext : String := "ghost/node-record/v1"

def defaultHandshakeTimeoutSec : Nat := 5
def defaultMaxMessageSize : Nat := 16777216
def headerSize : Nat := 4
def codeSize : Nat := 8
def tagSize : Nat := 16
def keySize : Nat := 32
def nonceSize : Nat := 12
def initialReadChunk : Nat := 65536
def maxReadChunk : Nat := 262144
def rekeyInterval : Nat := 1048576

-- Quantum-safe discovery (p2p/qsdisc)
def maxPacketSize : Nat := 1280
def maxNeighbors : Nat := 16
def maxAmplification : Nat := 2
def findnodeSize : Nat := 640
def numBuckets : Nat := 17
def bucketSize : Nat := 16
def maxReplacements : Nat := 10
def bucketIPLimit : Nat := 2
def bucketSubnet : Nat := 24
def tableIPLimit : Nat := 10
def tableSubnet : Nat := 24
def provenTimeSec : Nat := 43200
def pingTimeoutSec : Nat := 5
def maxPendingPings : Nat := 512
def maxRemotePings : Nat := 448
def maxChallengePings : Nat := 32
def maxVerifications : Nat := 8
def maxSourceVerifications : Nat := 2
def verifySubnet : Nat := 24
def verifySubnet6 : Nat := 48
def verifyIntervalSec : Nat := 60
def maxVerifyStarts : Nat := 1024
def maxSourceVerifyStarts : Nat := 64
def maxRemoteVerifyStarts : Nat := 768
def maxVerifyRetries : Nat := 64
def maxFailed : Nat := 1024
def failedTimeSec : Nat := 600
def sourceRate : Nat := 10
def sourceBurst : Nat := 20
def cookieReserve : Nat := 10
def maxSources : Nat := 1024
def lookupAlpha : Nat := 3
def lookupResults : Nat := 16
def maxRevalidateFails : Nat := 3

def pingPacket : Nat := 1
def pongPacket : Nat := 2
def findnodePacket : Nat := 3
def neighborsPacket : Nat := 4
def tokenSize : Nat := 16
def cookieSize : Nat := 16
def hashBits : Nat := 256
def bucketMinDistance : Nat := 239

-- Peer ban tracker and handler limits (eth/peerban.go, eth/handler.go, params/ghost/proofadmit.go)
def peerBanSigStrikes : Nat := 2
def peerBanWindowSec : Nat := 600
def peerBanDurationSec : Nat := 900
def peerBanMaxDurationSec : Nat := 3600
def sigBudgetPeers : Nat := 1024
def proofFailLimit : Nat := 3
def proofPeerBudget : Nat := 4
def accountTxMaxBytes : Nat := 131072
def proofTxMaxBytes : Nat := 1572864

-- Public RPC limits (internal/ethapi/ghostlimit.go, internal/ethapi/api.go, eth/filters/)
def ghostReadUnits : Nat := 16
def ghostReadRate : Nat := 32
def ghostReadBurst : Nat := 64
def ghostReadWaitSec : Nat := 2
def ghostReadSources : Nat := 4096
def ghostRestoreUnits : Nat := 4
def ghostRestoreRate : Nat := 16
def ghostRestoreBurst : Nat := 32
def ethReadUnits : Nat := 12
def ethReadRate : Nat := 32
def ethReadBurst : Nat := 64

def ethCostGetBlockReceipts : Nat := 1
def ethCostGetProof : Nat := 2
def ethCostCall : Nat := 4
def ethCostGetLogs : Nat := 4
def ethCostGetFilterLogs : Nat := 4
def ethCostEstimateGas : Nat := 6
def ethCostCreateAccessList : Nat := 6

def maxTopics : Nat := 4
def maxSubTopics : Nat := 1000
def maxAddresses : Nat := 1000
def maxLogBlockRange : Nat := 2000
def maxLogResults : Nat := 10000
def maxActiveFilters : Nat := 256

end Ghost.P2P
