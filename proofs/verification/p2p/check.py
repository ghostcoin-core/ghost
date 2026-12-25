"""Kernel checks for quantum-safe P2P transport, discovery, peer bans, and public RPC limits."""

from pathlib import Path
import re
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]

MODULES = (
    "P2PLayout Handshake Discovery PeerBan RpcLimits P2PRows P2PCases"
).split()

REQUIRED = {
    *("Ghost.P2P.Handshake." + name for name in (
        "handshakeSizes distinctProtocolDomains allTagsFitSingleByte taggedInputInjective "
        "noClassicalDowngrade noPQOnlyDowngrade noUnauthenticatedSession wrongDialDestRefused "
        "requiresHybridAndPQAuth disjointDirectionalKeys crossedRoleKeysMatch hybridKeySensitivity "
        "handshakeOnce noTransferBeforeHandshake failedHandshakeBlocksTransfer failureClosesConn "
        "readLimitNoOverflow recordRejectsTruncatedAndOversized writeAcceptedMatchesReader "
        "advanceCounterBound advanceNExact nonceNeverWraps uniqueKeyNoncePair"
    ).split()),
    *("Ghost.P2P.Discovery." + name for name in (
        "decodeRejectsOversized decodeRejectsEmpty decodeRejectsTooManyNeighbors decodeBounded "
        "findnodeRequiresCookieAndProven findnodeAmplificationBound findnodePaddingMatchesCap "
        "bucketIndexInRange emptyTableInv tableStepPreservesInv tableTracePreservesInv "
        "totalEntriesBounded totalReplacementsBounded selfNeverInTable "
        "chargeStartPreservesInv verifyTraceBounded verifyCooldownEnforced localLookupHeadroom "
        "startPingPreservesInv forgedNeverDrainsCookieReserve"
    ).split()),
    *("Ghost.P2P.PeerBan." + name for name in (
        "lruEmptyInv lruGetPreservesInv lruAddPreservesInv lruEvictsOldest loopbackNeverHasSubnet "
        "backoffBounded backoffSchedule firstSigStrikeDoesNotBan secondSigStrikeInWindowBans "
        "staleSigStrikeResets proofDropBansImmediately banExpiresAtDeadline "
        "trackerInvalidSigPreservesInv trackerProofDropPreservesInv loopbackNeverBansOtherPeer "
        "nonLoopbackSubnetBansSiblingPeer unsupportedNeverCharged benignBatchNoPenalty "
        "proofFailExactThreshold mixedBatchProofDropNotMaskedByInvalidSig "
        "snapWithoutEthRefused bannedPeerRefusedSnapFirst bannedPeerRefusedEthFirst"
    ).split()),
    *("Ghost.P2P.RpcLimits." + name for name in (
        "allHeavyEthCostsWithinLimit ethOpsPreserveGhostAndRestore restoreOpsPreserveGhostAndEth "
        "acquirePreservesLimiterInv limiterTraceBounded tokenDebtLowerBound singleInstantSpendBound "
        "maxInstantBudgets ipcSkipsRateLimitKeepsConcurrency nonLoopbackIgnoresForwarded "
        "loopbackUsesOnlyLastForwarded trailingInvalidFallsBackToLoopback logRangeSpanIff "
        "exactMaxBlockSpanAccepted oneOverMaxBlockSpanRejected reversedRangeRejected "
        "streamLogsBounded singleAndPendingBounded activeFiltersBoundedStep "
        "activeFiltersBoundedTrace atCapAllFourConstructorsRefuse uninstallFreesSlot"
    ).split()),
    *("Ghost.P2P.Cases." + name for name in (
        "qsconnRuntimeMatchesLayout qsdiscRuntimeMatchesLayout qsconnModelMatchesNode "
        "qsdiscModelMatchesNode peerBanModelMatchesNode handshakeFixtureOK rpcBoundaryFixturesOK"
    ).split()),
}

FORBIDDEN_PATTERNS = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("custom axiom", re.compile(r"(?m)^\s*(?:private\s+)?axiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
)


def check_clean_source(path):
    text = path.read_text()
    for label, pattern in FORBIDDEN_PATTERNS:
        require(pattern.search(text) is None, f"Forbidden {label} found in {path.name}")


def main(work):
    work.mkdir(parents=True, exist_ok=True)
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        source = HERE / path.name
        check_clean_source(source)
        if not path.exists():
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"{name} differs from the pinned source")
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", path.name], work,
                     LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, name))
    require(REQUIRED == seen, f"Changed kernel results {sorted(REQUIRED ^ seen)}")

    bad = work / "negative"
    if bad.exists():
        shutil.rmtree(bad)
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)

    negatives = (
        ("ClassicalDowngrade.lean",
         "import P2PCases\nopen Ghost.P2P.Handshake Ghost.P2P.Cases\n"
         "example : (establish sampleHTr sampleHKex sampleXof sampleHID .initiator "
         "(some sampleRespID) { sampleKex with ssMLKEM := none } sampleAuth).isSome = true := by decide\n",
         "a classical-only handshake without ML-KEM-768"),
        ("SameDirKeys.lean",
         "import P2PCases\nopen Ghost.P2P.Handshake Ghost.P2P.Cases\n"
         "example : (deriveDirKeys sampleHTr sampleHKex sampleXof 701 809 sampleTranscript).1 = "
         "(deriveDirKeys sampleHTr sampleHKex sampleXof 701 809 sampleTranscript).2 := by decide\n",
         "identical directional session keys"),
        ("UnauthHandshake.lean",
         "import P2PCases\nopen Ghost.P2P.Handshake Ghost.P2P.Cases\n"
         "example : (establish sampleHTr sampleHKex sampleXof sampleHID .initiator "
         "(some sampleRespID) sampleKex { sampleAuth with sigValid := false }).isSome = true := by decide\n",
         "an unauthenticated handshake with an invalid ML-DSA-44 signature"),
        ("OversizedDiscovery.lean",
         "import P2PCases\nopen Ghost.P2P Ghost.P2P.Discovery\n"
         "example : decodeOk ⟨maxPacketSize + 1, pingPacket, 0, []⟩ = true := by decide\n",
         "an oversized 1281-byte discovery packet"),
        ("UnprovenAmplification.lean",
         "import P2PCases\nopen Ghost.P2P.Discovery\n"
         "example : (answerFindnode (fun n => 64 + 60 * n) false true 640 16).isSome = true := by decide\n",
         "a findnode response without a valid cookie"),
        ("LoopbackSubnetBan.lean",
         "import P2PCases\nopen Ghost.P2P.PeerBan\n"
         "example : trackerIsBanned 1000 (trackerRecordProofDrop 1000 (emptyBanTracker 16) "
         "(keysFor 10 .loopback)) (keysFor 11 .loopback) = true := by decide\n",
         "a loopback peer ban spilling onto a sibling loopback peer"),
        ("LRUCapOverflow.lean",
         "import P2PCases\nopen Ghost.P2P.PeerBan\n"
         "def full3 : BanTracker := trackerRecordProofDrop 1000 "
         "(trackerRecordProofDrop 1000 (trackerRecordProofDrop 1000 (emptyBanTracker 3) [.peer 1]) [.peer 2]) [.peer 3]\n"
         "example : (trackerRecordProofDrop 1000 full3 [.peer 4]).entries.length = 4 := by decide\n",
         "an LRU peer-ban tracker overflowing its capacity"),
        ("BanBelowThreshold.lean",
         "import P2PCases\nopen Ghost.P2P.PeerBan\n"
         "example : (trackerRecordInvalidSig 1000 (emptyBanTracker 16) [.peer 1]).2 = true := by decide\n",
         "banning a peer after a single invalid-signature strike below threshold"),
        ("UnsupportedPenalty.lean",
         "import P2PCases\nopen Ghost.P2P.PeerBan\n"
         "example : proofCharged .proofUnsupported = true := by decide\n",
         "charging ErrProofUnsupported as a peer proof failure"),
        ("LogSpan2001.lean",
         "import P2PCases\nopen Ghost.P2P Ghost.P2P.RpcLimits\n"
         "example : acceptLogRange 100 (100 + maxLogBlockRange) = true := by decide\n",
         "an inclusive log query span of 2,001 blocks"),
        ("LogResults10001.lean",
         "import P2PCases\nopen Ghost.P2P Ghost.P2P.RpcLimits\n"
         "example : acceptLogCount (maxLogResults + 1) = true := by decide\n",
         "a log query returning 10,001 results"),
        ("ActiveFilters257.lean",
         "import P2PCases\nopen Ghost.P2P.RpcLimits Ghost.P2P.Cases\n"
         "example : (installFilter sampleFullFilters 999 .block).isSome = true := by decide\n",
         "installing a 257th active polling filter"),
    )

    for filename, content, reason in negatives:
        (bad / filename).write_text(content)
        bridge["must_reject"](bad, filename, reason)

    print(f"Checked {len(seen)} P2P, discovery, peer-ban, and RPC limit theorems with {len(negatives)} negative controls.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check.py <work-dir>")
    main(Path(sys.argv[1]).resolve())
