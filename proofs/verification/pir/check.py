"""Kernel checks for the PIR server/client protocol, ring lifecycle, and query-shape privacy."""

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
    "PirLayout SnapshotRing ServeBounds QueryPrivacy PirRows PirCases"
).split()
REQUIRED = {"Ghost.PIRProtocol." + name for name in (
    # SnapshotRing.lean
    "snapshotNumberBounds snapshotNumberMaxMultiple "
    "addModRange subModRange signedModRange "
    "ringStepPreservesInv ringRunPreservesInv ringCapBound singleSlotCap "
    "lookupByIdUnique lookupByIdComplete lookupByIdMiss lookupByHeightUnique "
    "stagedNotServed unreadyCommitDiscarded singleSlotEvictsOld "
    "restartPreservesCommittedDiscardsStaged "
    "bulkStepPreservesInv bulkRunPreservesInv bulkPrunedRestartNoStale bulkNextAnchorRecovers "
    # ServeBounds.lean
    "locateInBounds locateCellOffsetFits locateRejectsOutOfRange "
    "decodeQueryStrictBounds decodeRejectsOversized decodeRejectsCoeffOutOfRange "
    "refusedQueryZeroWork perRequestWorkBounded serveDeterministic "
    "windowBatchWorkBounded windowRefusalPreservesBudget "
    "bulkBlocksBounds treeTopsBounded pageSetWindowBounds "
    "hintBucketBounds indexBucketBitsBounded indexBucketDecodeSafe "
    # QueryPrivacy.lean
    "mulModRange clientQueryAlwaysAccepted queryWireLengthIndependent "
    "queryEnvelopeIndependent serverExecutionIndependent distinctTargetSameObservation "
    "clientWorkIndependent bulkEndpointsWalletIndependent "
    "bulkPageSetShapeIndependent bulkSmallTreeIdenticalRange "
    # PirCases.lean
    "layoutConstantsConsistent observedShapesValid observedRefusalsMatch "
    "observedPairsEqualShape observedLifecycleValid observedRestartValid "
    "observedBulkValid observedHintValid"
).split()}

FORBIDDEN_PATTERNS = (
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (re.compile(r"^\s*axiom\b", re.MULTILINE), "custom axiom"),
)


def scan_sources():
    for name in MODULES:
        src = (HERE / f"{name}.lean").read_text()
        stripped = "\n".join(line.split("--", 1)[0] for line in src.splitlines())
        for pattern, label in FORBIDDEN_PATTERNS:
            require(not pattern.search(stripped), f"{name}.lean contains forbidden {label}")


def main(work):
    scan_sources()
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        source = HERE / path.name
        if not path.exists():
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"{name} differs from the node")
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", path.name], work,
                     LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, name))
    require(REQUIRED == seen, f"Changed kernel results {sorted(REQUIRED ^ seen)}")

    bad = work / "negative"
    bad.mkdir(exist_ok=True)
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)

    negatives = [
        (
            "RingOverflow.lean",
            "import SnapshotRing\nopen Ghost.PIRProtocol\n"
            "example : (runRing snapshotterSlots RingState.empty [\n"
            "  .beginBuild ⟨1, 10, 0, true, true⟩, .commitStaged 8,\n"
            "  .beginBuild ⟨2, 20, 20, true, true⟩, .commitStaged 8\n"
            "]).committed.length = 2 := by decide\n",
            "retaining two snapshots in a single-slot ring",
        ),
        (
            "MultiCapOverflow.lean",
            "import SnapshotRing\nopen Ghost.PIRProtocol\n"
            "example : (runRing 2 RingState.empty [\n"
            "  .beginBuild ⟨1, 10, 0, true, true⟩, .commitStaged 8,\n"
            "  .beginBuild ⟨2, 20, 20, true, true⟩, .commitStaged 8,\n"
            "  .beginBuild ⟨3, 30, 40, true, true⟩, .commitStaged 8\n"
            "]).committed.length = 3 := by decide\n",
            "exceeding bounded capacity two in the snapshot ring",
        ),
        (
            "UncommittedServed.lean",
            "import SnapshotRing\nopen Ghost.PIRProtocol\n"
            "example : (lookupById (ringStep snapshotterSlots RingState.empty\n"
            "  (.beginBuild ⟨7, 70, 20, true, false⟩)) 7).isSome = true := by decide\n",
            "serving a staged uncommitted snapshot before commit",
        ),
        (
            "UnreadyCommitted.lean",
            "import SnapshotRing\nopen Ghost.PIRProtocol\n"
            "example : (runRing snapshotterSlots RingState.empty [\n"
            "  .beginBuild ⟨9, 90, 20, false, true⟩, .commitStaged 8\n"
            "]).committed.length = 1 := by decide\n",
            "committing a build whose roots were not verified",
        ),
        (
            "EvictedStaleServed.lean",
            "import SnapshotRing\nopen Ghost.PIRProtocol\n"
            "example : (lookupById (runRing snapshotterSlots RingState.empty [\n"
            "  .beginBuild ⟨1, 10, 0, true, true⟩, .commitStaged 8,\n"
            "  .beginBuild ⟨2, 20, 20, true, true⟩, .commitStaged 8\n"
            "]) 1).isSome = true := by decide\n",
            "serving an evicted stale snapshot after replacement",
        ),
        (
            "RestartKeepsStaged.lean",
            "import SnapshotRing\nopen Ghost.PIRProtocol\n"
            "example : (runRing snapshotterSlots RingState.empty [\n"
            "  .beginBuild ⟨5, 50, 20, true, false⟩, .restart\n"
            "]).staged.isSome = true := by decide\n",
            "retaining an incomplete staged build across restart",
        ),
        (
            "OversizedQuery.lean",
            "import ServeBounds\nopen Ghost.PIRProtocol\n"
            "def s0 : Shape := ⟨1, 380, 300, 10, 1, 6, 5⟩\n"
            "def validCols5 : List (List Nat) := List.replicate 5 (List.replicate ringN 0)\n"
            "example : (decodeQueryGate s0 ⟨queryMagic, 1, 5, expectedQueryBytes 5 + 1, validCols5⟩).isOk = true := by decide\n",
            "accepting a query one byte over expectedQueryBytes",
        ),
        (
            "MismatchedSeed.lean",
            "import ServeBounds\nopen Ghost.PIRProtocol\n"
            "def s0 : Shape := ⟨1, 380, 300, 10, 1, 6, 5⟩\n"
            "def validCols5 : List (List Nat) := List.replicate 5 (List.replicate ringN 0)\n"
            "example : (decodeQueryGate s0 ⟨queryMagic, 2, 5, expectedQueryBytes 5, validCols5⟩).isOk = true := by decide\n",
            "accepting a query for a stale snapshot seed",
        ),
        (
            "MismatchedGridCount.lean",
            "import ServeBounds\nopen Ghost.PIRProtocol\n"
            "def s0 : Shape := ⟨1, 380, 300, 10, 1, 6, 5⟩\n"
            "def validCols5 : List (List Nat) := List.replicate 5 (List.replicate ringN 0)\n"
            "example : (decodeQueryGate s0 ⟨queryMagic, 1, 6, expectedQueryBytes 5, validCols5⟩).isOk = true := by decide\n",
            "accepting a query whose header column count mismatches the grid",
        ),
        (
            "BadCoeffQuery.lean",
            "import ServeBounds\nopen Ghost.PIRProtocol\n"
            "def s1 : Shape := ⟨1, 380, 1, 10, 1, 1, 1⟩\n"
            "def badCol : List Nat := modulusQ :: List.replicate (ringN - 1) 0\n"
            "example : (decodeQueryGate s1 ⟨queryMagic, 1, 1, expectedQueryBytes 1, [badCol]⟩).isOk = true := by\n"
            "  simp [decodeQueryGate, s1, queryMagic, expectedQueryBytes, headerBytes, queryColBytes,\n"
            "    allCoeffsBelowQ, badCol, ringN, modulusQ]\n"
            "  decide\n",
            "accepting a full-length query vector containing a coefficient equal to Q",
        ),
        (
            "CoeffAtModulus.lean",
            "import ServeBounds\nopen Ghost.PIRProtocol\n"
            "example : ([0, modulusQ - 1, modulusQ]).all (fun c => decide (c < modulusQ)) = true := by decide\n",
            "accepting a query coefficient equal to Q",
        ),
        (
            "RefusedDoesWork.lean",
            "import ServeBounds\nopen Ghost.PIRProtocol\n"
            "def s0 : Shape := ⟨1, 380, 300, 10, 1, 6, 5⟩\n"
            "example : (serveRequest s0 true ⟨queryMagic, 1, 5, expectedQueryBytes 5 + 1, []⟩).macWork > 0 := by decide\n",
            "charging matrix work for a malformed query",
        ),
        (
            "UnequalTargetShape.lean",
            "import PirCases\nopen Ghost.PIRProtocol\n"
            "example : observedPairs.any (fun p => p.queryBytesA != p.queryBytesB || p.answerBytesA != p.answerBytesB) = true := by decide\n",
            "claiming two distinct target indices yield different wire sizes",
        ),
        (
            "OutOfBoundsBulkOffset.lean",
            "import ServeBounds\nopen Ghost.PIRProtocol\n"
            "example : 20 ∈ serveBlocks 23 0 ∨ 24 ∈ serveBlocks 23 0 := by decide\n",
            "returning an anchor or post-head block in bulk tail fallback",
        ),
        (
            "HintSlotOverflow.lean",
            "import PirCases\nopen Ghost.PIRProtocol\n"
            "example : observedHint.inlineSlots > hintSlots ∨ observedHint.overflowOffset + observedHint.overflowCount > observedHint.totalOverflow := by decide\n",
            "overflowing inline hint slots or the overflow slice",
        ),
    ]

    for filename, content, reason in negatives:
        (bad / filename).write_text(content)
        bridge["must_reject"](bad, filename, reason)

    print(f"Checked {len(seen)} PIR protocol results and rejected {len(negatives)} negative controls.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
