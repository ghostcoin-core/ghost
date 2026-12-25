-- Generated from live ghost-node execution by record_test.go.
namespace Ghost.P2P.Rows

def qsconnRuntimeSizes : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (32, 1184, 1088, 1216, 1120, 3734, 1312, 2420, 1, 16777216)

def qsdiscRuntimeSizes : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (1280, 16, 2, 640, 17, 16, 10, 512, 448, 32, 1024, 768, 64, 10, 20, 10)

def qsconnObservations : List (String × Bool) := [
  ("readBeforeHandshake", false),
  ("writeBeforeHandshake", false),
  ("hybridHandshakeOK", true),
  ("secondHandshake", false),
  ("frameRoundTrip", true),
  ("oversizeWrite", false),
  ("readLimitedOverCap", false),
  ("wrongDialledNodeID", false),
  ("verifyRecordMLDSA44", true),
  ("verifyRecordScheme0", false),
  ("verifyRecordScheme2", false)]

def qsdiscObservations : List (String × Bool) := [
  ("decodeEmpty", false),
  ("decodeOversized1281", false),
  ("decodeType0", false),
  ("decodeType5", false),
  ("pongAtMostPing", true),
  ("findnodePaddedInBounds", true),
  ("neighbors16Accepted", true),
  ("neighbors17Encode", false),
  ("neighbors17Decode", false),
  ("neighborBadIPLen", false)]

def peerBanAndRpcObservations : List (String × Bool) := [
  ("strike1Banned", false),
  ("strike1Active", false),
  ("strike2InWindowBanned", true),
  ("strike2PeerActive", true),
  ("strike2SubnetSiblingActive", true),
  ("strike2UnrelatedActive", false),
  ("ban1BeforeExpiry", true),
  ("ban1AtExpiry", false),
  ("staleStrikeBanned", false),
  ("backoff15mBefore", true),
  ("backoff15mAt", false),
  ("backoff30mBefore", true),
  ("backoff30mAt", false),
  ("backoff60mBefore", true),
  ("backoff60mAt", false),
  ("backoffCap60mBefore", true),
  ("backoffCap60mAt", false),
  ("lruCapRespected", true),
  ("lruRefreshedKept", true),
  ("lruOldestEvicted", true),
  ("lruRecentKept", true),
  ("loopbackV4", true),
  ("loopbackV6", true),
  ("loopbackMappedV4", true),
  ("publicV4IsLoopback", false),
  ("nilPeerSubnetEmpty", true),
  ("loopbackSelfBanned", true),
  ("loopbackSiblingBanned", false),
  ("chargedUnsupported", false),
  ("chargedBusy", false),
  ("chargedFailed", true),
  ("chargedRejectedBefore", true),
  ("chargedOversized", true),
  ("belowProofLimitBanned", false),
  ("mixedBatchProofDropBanned", true),
  ("bannedPeerSnapRefusedClean", true),
  ("ethReadAcquireOK", true)]

end Ghost.P2P.Rows
