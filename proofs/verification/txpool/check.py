"""Kernel checks for transaction pool routing, capacity, marker guard, and proof admission."""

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
    "PoolLayout PoolRouting PoolCapacity MarkerGuard ProofAdmission PoolRows PoolCases"
).split()

REQUIRED = {"Ghost.TxPool." + name for name in (
    # PoolRouting
    "disjointFilters routeOrderIndependent routeDeterministic "
    "bindingRefusedByAllSubpools bindingRefusedBeforeState legacySecpRefused "
    "directRevealRefused publicRootNotFetched validateOnlyAccount "
    "routedImpliesConsensusAccepted ghostDispatchComplete blobPoolAlwaysRefuses "
    # PoolCapacity
    "bundleGasMonotone bundleGasCapacitySound maxBlockBundleCapacity "
    "ghostPoolInitInv ghostPoolStepInv ghostPoolTraceInv ghostPoolMemoryBound "
    "priceBumpStrictIncrease priceBumpRejectsEqual priceBumpRejectsUnderpriced "
    "priceBumpMonotone legacyInitInv legacyStepInv legacyTraceBounded "
    "evictionOnlyDropsLowerPriority "
    # MarkerGuard
    "startRevealLeavesHeldUnchanged startActionLeavesHeldUnchanged "
    "invalidRevealCannotOccupyMarker unverifiedInFlightDoesNotBlockHonest "
    "spentCanonicalMarkerRejected duplicateMarkerFirstWins "
    "coinAndPolicyShareMarkerDomain invalidActionCannotSquat "
    "markerStepInv markerTracePreservesInv resetClearsSpentMarkersCleanly "
    "accountReplacementNoLeak "
    # ProofAdmission
    "minBindingGasMatchesLayout publicRootBoundTighterThanLegacyDivisor "
    "publicRootBoundImpliesBlockGas maxBlockPublicRootLimit "
    "publicRootZeroRefusedBeforeVerify publicRootOverLimitRefusedBeforeVerify "
    "publicRootUnmatchedStateRefusedBeforeVerify publicRootNeverRetained "
    "publicRootUnsupportedNotPenalized verifierPanicMapsToUnsupported "
    "badProofPenalizesAndBars proofGateInitInv proofGateStepInv "
    "proofPeerFailMonotone aboveProofMaxAlwaysCharged "
    "betweenCapsRequiresPreimageShape preimageFitsSizeClass "
    "statementCheckerGasBounded sigVerifierSharesSum "
    # PoolCases
    "observedConstantsMatch routingRowsMatch publicRootRowsMatch "
    "proofGateRowsMatch proofSizeRowsMatch markerLiveMatchesModel "
    "ghostCapMatchesModel replaceRowsMatch evictionMatchesModel "
).split()}

FORBIDDEN = (
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"(?m)^\s*admit\b|\bby\s+admit\b"), "admit tactic"),
    (re.compile(r"(?m)^\s*axiom\b"), "custom axiom"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
)


def strip_comments(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--.*", "", text)


def main(work):
    work.mkdir(parents=True, exist_ok=True)
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        source = HERE / path.name
        if not path.exists():
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"{name} differs from the node")
        clean = strip_comments(source.read_text())
        for pattern, label in FORBIDDEN:
            require(not pattern.search(clean), f"{name}.lean contains forbidden {label}")
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", path.name], work,
                     LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, name))
    require(REQUIRED == seen, f"Changed kernel results {sorted(REQUIRED ^ seen)}")

    bad = work / "negative"
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)

    negatives = [
        ("BindingSubpool.lean",
         "import PoolCases\nopen Ghost.TxPool\n"
         "example : routeSubpool true ghostBindingTxType ≠ .refusedUnsupported := by decide\n",
         "admitting 0x57 binding tx in a subpool"),
        ("LegacySubpool.lean",
         "import PoolCases\nopen Ghost.TxPool\n"
         "example : routeSubpool true dynamicFeeTxType = .legacyPool := by decide\n",
         "admitting legacy EIP-1559 tx in legacy subpool"),
        ("DirectReveal.lean",
         "import PoolCases\nopen Ghost.TxPool\n"
         "example : checkTxType ghostDirectRevealTxType = .accepted := by decide\n",
         "accepting 0x58 direct reveal"),
        ("ExceedGhostCap.lean",
         "import PoolCases\nopen Ghost.TxPool\n"
         "example : (ghostPoolStep fillSixteenReveals (.admitReveal ⟨9999, ghostRevealEnvelopeSize, 0⟩ true)).reveals.length = 17 := by decide\n",
         "exceeding ghostpool 16-reveal cap"),
        ("ExceedLegacyCap.lean",
         "import PoolCases\nopen Ghost.TxPool\n"
         "example : (legacyStep legacyTraceSample (.insertOrReplace ⟨99, 99, 0, 1, 1, 1, 1, false, true, false⟩)).usedSlots = 6 := by decide\n",
         "exceeding legacypool slot cap"),
        ("UnderpricedReplace.lean",
         "import PoolCases\nopen Ghost.TxPool\n"
         "example : priceBumpOk defaultPriceBump 100 100 109 109 = true := by decide\n",
         "under-priced 9% replacement succeeding"),
        ("BadProofSquat.lean",
         "import PoolCases\nopen Ghost.TxPool\n"
         "example : hasMarker (submitReveal (markerPoolInit (fun _ => false)) sampleBadRev).1 sampleBadRev.key = true := by decide\n",
         "bad proof occupying a marker slot"),
        ("SpentCanonical.lean",
         "import PoolCases\nopen Ghost.TxPool\n"
         "example : (submitReveal (markerPoolInit (fun k => k == ⟨.coin, 30⟩)) sampleSpentRev).2.1 = .admitted := by decide\n",
         "admitting a reveal for an already-spent canonical marker"),
        ("RootOverLimit.lean",
         "import PoolCases\nopen Ghost.TxPool\n"
         "example : (admitPublicRoot [] 0 false maxBlockGasLimit 714 true true true .valid).verified = true := by decide\n",
         "verifying a public root above gasLimit / minBindingTxGas"),
        ("RootRetained.lean",
         "import PoolCases\nopen Ghost.TxPool\n"
         "example : (admitPublicRoot [] 0 false maxBlockGasLimit 1 true true true .valid).heldAfter.length = 1 := by decide\n",
         "retaining a verified public root in the pool"),
        ("PanicPenalized.lean",
         "import PoolCases\nopen Ghost.TxPool\n"
         "example : proofCharged (proofGateCheck (proofGateInit 1) .peer 17 10 1 101 true true true .verifierPanic).2 = true := by decide\n",
         "penalizing a verifier panic as a bad proof"),
        ("OversizedProofTx.lean",
         "import PoolCases\nopen Ghost.TxPool\n"
         "example : checkProofTxSize ghostAccountTxType true (proofTxMaxBytes + 1) preimageInputSize = .proofClassProvisional := by decide\n",
         "accepting a 0x52 transaction above ProofTxMaxBytes"),
    ]
    for filename, code, reason in negatives:
        (bad / filename).write_text(code)
        bridge["must_reject"](bad, filename, reason)

    print(f"Checked {len(seen)} transaction pool theorems and {len(negatives)} negative controls.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
