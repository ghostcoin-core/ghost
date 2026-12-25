-- Generated from live node tests by record_test.go.
-- Do not edit by hand; regenerate via project.py.
import PoolRouting
import MarkerGuard
import ProofAdmission

namespace Ghost.TxPool

def observedMinBindingGas : Nat := 42024
def observedMaxBundleCap : Nat := 31

/-- (txType, checkTxType, legacyFilter, ghostFilter, blobFilter, filterType, validateTypeGate) -/
def routingRows : List (Nat × TypeVerdict × Bool × Bool × Bool × Bool × ValidateTypeGate) := [
  (0, .secp256k1Refused, false, false, false, false, .secp256k1Refused),
  (1, .secp256k1Refused, false, false, false, false, .secp256k1Refused),
  (2, .secp256k1Refused, false, false, false, false, .secp256k1Refused),
  (3, .secp256k1Refused, false, false, false, false, .secp256k1Refused),
  (80, .accepted, false, true, false, true, .unsupported),
  (81, .accepted, false, true, false, true, .unsupported),
  (82, .accepted, true, false, false, true, .ok),
  (83, .accepted, false, true, false, true, .unsupported),
  (84, .accepted, false, true, false, true, .unsupported),
  (85, .accepted, false, true, false, true, .unsupported),
  (86, .accepted, false, true, false, false, .unsupported),
  (87, .accepted, false, false, false, false, .unsupported),
  (88, .unsupported, false, false, false, false, .unsupported)
]

/-- (gasLimit, count, stateOk, verifierAns, verdict, verified, peerCharged, heldAfter) -/
def publicRootRows : List (Nat × Nat × Bool × PublicRootVerifierAnswer × PublicRootVerdict × Bool × Bool × Bool) := [
  (30000000, 714, true, .valid, .errCount, false, false, false),
  (30000000, 1, false, .valid, .errStateBinding, false, false, false),
  (30000000, 1, true, .invalidProof, .errProof, true, true, false),
  (30000000, 2, true, .valid, .errNotPooled, true, false, false),
  (30000000, 1, true, .unsupported, .errUnsupported, false, false, false)
]

/-- (outcome, verdict, charged, rejected, passed, barredAt31, barredAt32) -/
def proofGateRows : List (PreimageOutcome × ProofGateVerdict × Bool × Bool × Bool × Bool × Bool) := [
  (.verifierPanic, .errProofUnsupported, false, false, false, false, false),
  (.verifierPanic, .errProofUnsupported, false, false, false, false, false),
  (.statementUnsupported, .errProofUnsupported, false, false, false, false, false),
  (.badProof, .errProofFailed, true, true, false, true, false),
  (.ok, .accepted, false, false, true, false, false)
]

/-- (txType, hasTo, size, dataLen, verdict, charged) -/
def proofSizeRows : List (Nat × Bool × Nat × Nat × ProofTxSizeVerdict × Bool) := [
  (82, true, 145, 100, .ordinaryOk, false),
  (82, true, 1411218, 1411169, .proofClassProvisional, false),
  (82, true, 200049, 200000, .oversizedData, false),
  (82, false, 1411198, 1411169, .oversizedData, false),
  (82, true, 1573937, 1573888, .proofTxOversized, true)
]

/-- Live marker anti-squatting, duplicate refusal, and canonical spend observations:
    (badProofBlockedHonest, concurrentBadBlockedHonest, dupRejectedNoLeak,
     loserDroppedOnReset, spentNewRejected, overGasBundleRejectedZeroVerify) -/
def markerLiveFlags : Bool × Bool × Bool × Bool × Bool × Bool :=
  (false, false, true, true, true, true)

/-- Live GhostPool capacity observation: (admittedCount, overflowRejected, trackedBytes) -/
def ghostCapObservation : Nat × Bool × Nat :=
  (16, true, 26223792)

/-- Live LegacyPool replacement rows: (bump, oldPrice, newPrice, accepted, countAfter, oldRemoved) -/
def replaceRows : List (Nat × Nat × Nat × Bool × Nat × Bool) := [
  (10, 100, 100, false, 1, false),
  (10, 100, 109, false, 1, false),
  (10, 100, 110, true, 1, true)
]

/-- Live LegacyPool eviction observation:
    (underpricedRejected, higherPricedAdmitted, lowestVictimEvicted, totalCountAfter, slotCap) -/
def evictionObservation : Bool × Bool × Bool × Nat × Nat :=
  (true, true, true, 5, 5)

end Ghost.TxPool
