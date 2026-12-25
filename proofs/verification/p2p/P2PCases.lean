import P2PLayout
import Handshake
import Discovery
import PeerBan
import RpcLimits
import P2PRows

namespace Ghost.P2P.Cases

open Ghost.P2P
open Ghost.P2P.Handshake
open Ghost.P2P.Discovery
open Ghost.P2P.PeerBan
open Ghost.P2P.RpcLimits
open Ghost.P2P.Rows

-- Canonical deterministic fixtures for kernel model-vs-node agreement and negative controls.

def sampleHTr (tr : Transcript) : Nat :=
  tr.initX25519 * 1000003 + tr.encapKey * 1009 + tr.respX25519 * 37 + tr.ciphertext

def sampleHKex (_tag : String) (ssK ssX th : Nat) : Nat :=
  ssK * 10000019 + ssX * 10007 + th

def sampleXof (k : Nat) : Direction → Nat
  | .initToResp => 2 * k
  | .respToInit => 2 * k + 1

def sampleHID (_tag : String) (scheme pk : Nat) : Nat :=
  scheme * 100003 + pk

def sampleTranscript : Transcript :=
  ⟨transcriptTag, 11, 22, 33, 44⟩

def sampleKex : KeyExchange :=
  ⟨initMsgSize, respMsgSize, some 701, some 809, sampleTranscript⟩

def sampleAuth : AuthFrame :=
  ⟨authMsgSize + tagSize, authMsgSize, schemeMLDSA44, 555, true, true, handshakeContext⟩

def sampleRespID : Nat :=
  sampleHID nodeIDTag schemeMLDSA44 555

def sampleSession : Option Session :=
  establish sampleHTr sampleHKex sampleXof sampleHID .initiator (some sampleRespID) sampleKex sampleAuth

def sampleEstConn : ConnState :=
  (runHandshake initConn true).1

-- Model predictions for live qsconn observations.
def expectedQSConnObservations : List (String × Bool) := [
  ("readBeforeHandshake", canTransfer initConn),
  ("writeBeforeHandshake", canTransfer initConn),
  ("hybridHandshakeOK", sampleSession.isSome),
  ("secondHandshake", (runHandshake sampleEstConn true).2),
  ("frameRoundTrip",
    canTransfer sampleEstConn &&
    acceptWrite 1024 5 &&
    acceptRecordLen (codeSize + tagSize) (codeSize + effectiveReadLimit 1024 0 + tagSize) (wireFrameBodyLen 5)),
  ("oversizeWrite", acceptWrite 1024 1025),
  ("readLimitedOverCap",
    acceptRecordLen (codeSize + tagSize) (codeSize + effectiveReadLimit 1024 512 + tagSize) (codeSize + 1024 + tagSize)),
  ("wrongDialledNodeID",
    (establish sampleHTr sampleHKex sampleXof sampleHID .initiator (some (sampleRespID + 1)) sampleKex sampleAuth).isSome),
  ("verifyRecordMLDSA44", decide (schemeMLDSA44 = schemeMLDSA44)),
  ("verifyRecordScheme0", decide (0 = schemeMLDSA44)),
  ("verifyRecordScheme2", decide (2 = schemeMLDSA44))]

-- Model predictions for live qsdisc observations.
def expectedQSDiscObservations : List (String × Bool) := [
  ("decodeEmpty", decodeOk ⟨0, pingPacket, 0, []⟩),
  ("decodeOversized1281", decodeOk ⟨maxPacketSize + 1, pingPacket, 0, []⟩),
  ("decodeType0", decodeOk ⟨2, 0, 0, []⟩),
  ("decodeType5", decodeOk ⟨2, 5, 0, []⟩),
  ("pongAtMostPing", decide (68 ≤ 68)),
  ("findnodePaddedInBounds", decide (findnodeSize ≤ findnodeSize ∧ findnodeSize ≤ maxPacketSize)),
  ("neighbors16Accepted", decodeOk ⟨900, neighborsPacket, maxNeighbors, List.replicate maxNeighbors 4⟩),
  ("neighbors17Encode", decodeOk ⟨950, neighborsPacket, maxNeighbors + 1, List.replicate (maxNeighbors + 1) 4⟩),
  ("neighbors17Decode", decodeOk ⟨950, neighborsPacket, maxNeighbors + 1, List.replicate (maxNeighbors + 1) 4⟩),
  ("neighborBadIPLen", decodeOk ⟨120, neighborsPacket, 1, [5]⟩)]

-- Model replay of the live peerban / handler / RPC observation sequence.
def modelPeerBanAndRpcObservations : List (String × Bool) :=
  let t0 := 1700000000
  let keysA := keysFor 1 (.ipv4 100)
  let keysSibling := keysFor 2 (.ipv4 100)
  let keysOther := keysFor 3 (.ipv4 200)
  let (tr1, s1Banned) := trackerRecordInvalidSig t0 (emptyBanTracker 16) keysA
  let s1Active := trackerIsBanned t0 tr1 keysA
  let t1 := t0 + peerBanWindowSec
  let (tr2, s2Banned) := trackerRecordInvalidSig t1 tr1 keysA
  let s2PeerActive := trackerIsBanned t1 tr2 [.peer 1]
  let s2SubnetActive := trackerIsBanned t1 tr2 keysSibling
  let s2OtherActive := trackerIsBanned t1 tr2 keysOther
  let b1BeforeExpiry := trackerIsBanned (t1 + peerBanDurationSec - 1) tr2 [.peer 1]
  let b1AtExpiry := trackerIsBanned (t1 + peerBanDurationSec) tr2 keysA
  let (trStale1, _) := trackerRecordInvalidSig t1 tr2 [.peer 9]
  let (_, staleSecondBanned) := trackerRecordInvalidSig (t1 + peerBanWindowSec + 1) trStale1 [.peer 9]

  -- Backoff progression: 15m -> 30m -> 60m -> capped 60m.
  let tb0 := emptyBanTracker 16
  let tb1 := trackerRecordProofDrop 1000 tb0 [.peer 77]
  let bo1Before := trackerIsBanned (1000 + 899) tb1 [.peer 77]
  let bo1At := trackerIsBanned (1000 + 900) tb1 [.peer 77]
  let tb2 := trackerRecordProofDrop 2000 tb1 [.peer 77]
  let bo2Before := trackerIsBanned (2000 + 1799) tb2 [.peer 77]
  let bo2At := trackerIsBanned (2000 + 1800) tb2 [.peer 77]
  let tb3 := trackerRecordProofDrop 4000 tb2 [.peer 77]
  let bo3Before := trackerIsBanned (4000 + 3599) tb3 [.peer 77]
  let bo3At := trackerIsBanned (4000 + 3600) tb3 [.peer 77]
  let tb4 := trackerRecordProofDrop 8000 tb3 [.peer 77]
  let bo4Before := trackerIsBanned (8000 + 3599) tb4 [.peer 77]
  let bo4At := trackerIsBanned (8000 + 3600) tb4 [.peer 77]

  -- Bounded LRU eviction at cap=3.
  let tl0 := emptyBanTracker 3
  let tl1 := trackerRecordProofDrop 1000 tl0 [.peer 1]
  let tl2 := trackerRecordProofDrop 1000 tl1 [.peer 2]
  let tl3 := trackerRecordProofDrop 1000 tl2 [.peer 3]
  let tl3' := (lruGet tl3 (.peer 1)).2
  let tl4 := trackerRecordProofDrop 1000 tl3' [.peer 4]
  let lruCapOK := decide (tl4.entries.length = 3)
  let lruP1 := trackerIsBanned 1000 tl4 [.peer 1]
  let lruP2Evicted := !trackerIsBanned 1000 tl4 [.peer 2]
  let lruP34 := trackerIsBanned 1000 tl4 [.peer 3] && trackerIsBanned 1000 tl4 [.peer 4]

  -- Loopback exemption.
  let trLoop := trackerRecordProofDrop 1000 (emptyBanTracker 16) (keysFor 10 .loopback)
  let loopSelf := trackerIsBanned 1000 trLoop (keysFor 10 .loopback)
  let loopOther := trackerIsBanned 1000 trLoop (keysFor 11 .loopback)

  -- Mixed batch proof-drop vs sig failure.
  let (trBefore, failsBefore, _) :=
    applyHandlerBatch 1000 53 .loopback 0 (emptyBanTracker 16) [.proofFailed, .proofFailed]
  let beforeLim := trackerIsBanned 1000 trBefore [.peer 53]
  let (trMixed, _, _) :=
    applyHandlerBatch 1000 53 .loopback failsBefore trBefore [.sigFailed, .proofFailed]
  let mixedBanned := trackerIsBanned 1000 trMixed [.peer 53]

  -- Banned peer refused cleanly across snap + eth.
  let snapClean :=
    match registerSnap 74 true ⟨[], [], []⟩ with
    | none => false
    | some ps1 =>
      match waitSnap 74 true ps1 with
      | none => false
      | some (ps2, _) =>
        let (ps3, acc) := completeEthAdmission 74 false true ps2
        !acc && decide (74 ∉ ps3.peers ∧ 74 ∉ ps3.snapPend ∧ 74 ∉ ps3.snapWait)

  -- Live ethRead acquire succeeds at cost 4.
  let ethAcq := (acquireOne initAllLimiters.eth .inProcess 0 0 ethCostGetLogs).isSome

  [ ("strike1Banned", s1Banned),
    ("strike1Active", s1Active),
    ("strike2InWindowBanned", s2Banned),
    ("strike2PeerActive", s2PeerActive),
    ("strike2SubnetSiblingActive", s2SubnetActive),
    ("strike2UnrelatedActive", s2OtherActive),
    ("ban1BeforeExpiry", b1BeforeExpiry),
    ("ban1AtExpiry", b1AtExpiry),
    ("staleStrikeBanned", staleSecondBanned),
    ("backoff15mBefore", bo1Before),
    ("backoff15mAt", bo1At),
    ("backoff30mBefore", bo2Before),
    ("backoff30mAt", bo2At),
    ("backoff60mBefore", bo3Before),
    ("backoff60mAt", bo3At),
    ("backoffCap60mBefore", bo4Before),
    ("backoffCap60mAt", bo4At),
    ("lruCapRespected", lruCapOK),
    ("lruRefreshedKept", lruP1),
    ("lruOldestEvicted", lruP2Evicted),
    ("lruRecentKept", lruP34),
    ("loopbackV4", (peerSubnet .loopback).isNone),
    ("loopbackV6", (peerSubnet .loopback).isNone),
    ("loopbackMappedV4", (peerSubnet .loopback).isNone),
    ("publicV4IsLoopback", (peerSubnet (.ipv4 100)).isNone),
    ("nilPeerSubnetEmpty", (peerSubnet .invalid).isNone),
    ("loopbackSelfBanned", loopSelf),
    ("loopbackSiblingBanned", loopOther),
    ("chargedUnsupported", proofCharged .proofUnsupported),
    ("chargedBusy", proofCharged .proofBusy),
    ("chargedFailed", proofCharged .proofFailed),
    ("chargedRejectedBefore", proofCharged .proofRejectedBefore),
    ("chargedOversized", proofCharged .proofOversized),
    ("belowProofLimitBanned", beforeLim),
    ("mixedBatchProofDropBanned", mixedBanned),
    ("bannedPeerSnapRefusedClean", snapClean),
    ("ethReadAcquireOK", ethAcq) ]

def sampleFullFilters : List Nat := List.range maxActiveFilters

-- Kernel verification of AST layout <-> Go runtime <-> Lean model agreement.

theorem qsconnRuntimeMatchesLayout :
    qsconnRuntimeSizes =
      (x25519KeySize, mlkemEncapsulationKeySize, mlkemCiphertextSize,
       initMsgSize, respMsgSize, authMsgSize,
       publicKeySize, signatureSize, schemeMLDSA44, defaultMaxMessageSize) := rfl

theorem qsdiscRuntimeMatchesLayout :
    qsdiscRuntimeSizes =
      (maxPacketSize, maxNeighbors, maxAmplification, findnodeSize,
       numBuckets, bucketSize, maxReplacements,
       maxPendingPings, maxRemotePings, maxChallengePings,
       maxVerifyStarts, maxRemoteVerifyStarts, maxSourceVerifyStarts,
       sourceRate, sourceBurst, cookieReserve) := rfl

theorem qsconnModelMatchesNode :
    qsconnObservations = expectedQSConnObservations ∧ qsconnObservations.length = 11 := by
  decide

theorem qsdiscModelMatchesNode :
    qsdiscObservations = expectedQSDiscObservations ∧ qsdiscObservations.length = 10 := by
  decide

theorem peerBanModelMatchesNode :
    peerBanAndRpcObservations = modelPeerBanAndRpcObservations ∧
    peerBanAndRpcObservations.length = 37 := by
  decide

theorem handshakeFixtureOK :
    sampleSession.isSome = true ∧
    (deriveDirKeys sampleHTr sampleHKex sampleXof 701 809 sampleTranscript).1 ≠
    (deriveDirKeys sampleHTr sampleHKex sampleXof 701 809 sampleTranscript).2 := by
  decide

theorem rpcBoundaryFixturesOK :
    acceptLogRange 100 (100 + maxLogBlockRange - 1) = true ∧
    acceptLogRange 100 (100 + maxLogBlockRange) = false ∧
    acceptLogCount maxLogResults = true ∧
    acceptLogCount (maxLogResults + 1) = false ∧
    sampleFullFilters.length = maxActiveFilters ∧
    (installFilter sampleFullFilters 999 .block).isNone = true := by
  decide

end Ghost.P2P.Cases

#print axioms Ghost.P2P.Cases.qsconnRuntimeMatchesLayout
#print axioms Ghost.P2P.Cases.qsdiscRuntimeMatchesLayout
#print axioms Ghost.P2P.Cases.qsconnModelMatchesNode
#print axioms Ghost.P2P.Cases.qsdiscModelMatchesNode
#print axioms Ghost.P2P.Cases.peerBanModelMatchesNode
#print axioms Ghost.P2P.Cases.handshakeFixtureOK
#print axioms Ghost.P2P.Cases.rpcBoundaryFixturesOK
