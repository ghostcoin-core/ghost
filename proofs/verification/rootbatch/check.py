"""Kernel checks for root-index publication on the selected branch."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "PhysicalKeys BatchPlan FiniteEdits Publication CommitHistory BatchPacking BatchRows "
    "BatchExamples RootWalk WalkDecision WalkParents WalkRows WalkFixtures "
).split()
REQUIRED = {"Ghost.RootBatch." + name for name in (
    "matches_iff changeAt otherKey otherKind runAppend endValue disjoint overwrite ignored "
    "commandEffect disconnect cellCorrect plannedResult eraseAll fillAll rebuiltResult onList "
    "enumerate finiteChain canClear canRestore remainsFinite noDelete canStage onDisk withoutHead "
    "staysFinite installReady stagePossible recover allowed project erasure trustworthy stillFinite "
    "preciseLookup notSelected beforeUse onlyOnce excludesRelease invisibleRows cannotUseIncomplete "
    "committedOrAbandoned rebuildSame packedLast unpackLast reversed injective digitEqual "
    "digitsSmall fourLevels entriesFit sample0 sample1 sample2 sample3 sample4 sample5 sample6 "
    "sample7 sample8 sample9 sample10 sample11 sample12 sample13 sample14 "
    "sameCut locateCut observedHashes "
    "sameAnswer sameFallback admissionReads requiresMatch rereadFork rereadHead rereadIndex sideObservation acceptedExactly "
    "sameDifferent sameTouch sameMeeting sameEdits commonReference pairedCost "
    "recordedWalk oldWalk walksRecorded sharedParent distinctCopies "
).split()}


def main(work):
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
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    (bad / "EraseEarlier.lean").write_text(
        "import BatchExamples\nopen Ghost.RootBatch\n"
        "example : command 4 (some 2) false (some 6) = some (some 6) := by decide\n")
    bridge["must_reject"](bad, "EraseEarlier.lean", "overwriting an earlier surviving root")
    (bad / "LeaveStale.lean").write_text(
        "import BatchExamples\nopen Ghost.RootBatch\n"
        "example : command 2 (some 3) true none = none := by decide\n")
    bridge["must_reject"](bad, "LeaveStale.lean", "keeping a removed root")
    (bad / "SkippedMove.lean").write_text(
        "import BatchExamples\nopen Ghost.RootBatch\n"
        "example : command 1 (some 4) true (some 2) = some none := by decide\n")
    bridge["must_reject"](bad, "SkippedMove.lean", "deleting a reintroduced root")
    (bad / "Missing.lean").write_text(
        "import BatchExamples\nopen Ghost.RootBatch\n"
        "example : digit none = digit (some 0) := by decide\n")
    bridge["must_reject"](bad, "Missing.lean", "confusing a missing root with the genesis root")
    (bad / "HeightLoss.lean").write_text(
        "import BatchExamples\nopen Ghost.RootBatch\n"
        "example : heights 0 = heights 1 := by decide\n")
    bridge["must_reject"](bad, "HeightLoss.lean", "losing an index change")
    (bad / "StaleApproval.lean").write_text(
        "import BatchExamples\nopen Ghost.RootBatch\n"
        "example : eligible 0 = eligible 1 := by decide\n")
    bridge["must_reject"](bad, "StaleApproval.lean", "treating different sets of earlier roots as interchangeable")
    (bad / "Shift.lean").write_text(
        "import BatchExamples\nopen Ghost.RootBatch\n"
        "example : pack 8 [0,1,2] = pack 8 [1,0,2] := by decide\n")
    bridge["must_reject"](bad, "Shift.lean", "swapping two packed keys")
    bridge["reject_examples"](bad, "import WalkFixtures\nopen Ghost.RootBatch Ghost.Root\n", [
        ("ExtraHash", "walkHashes 0 = 2", "hashing a canonical header twice"),
        ("SecondFork", "atBoundary 2 3 = true", "stopping on a different canonical header"),
        ("StaleFork", "saveFork 2 = 3", "retaining a different observation at the fork"),
        ("SamePointer", "needsHashes 2 2 = true", "charging two hashes for a shared parent"),
        ("SameHash", "different (fun _ => 8) true (3,5) = true", "disconnecting equal copies"),
        ("WrongAncestor", "different id true (3,5) = false", "stopping at two distinct parents"),
        ("SideApproval", "verdict true walkRows[1] = .accept", "accepting after the head changed"),
        ("ReadFailure", "verdict true walkRows[4] = .unavailable", "treating a read error as fallback"),
    ])
    print(f"Checked {len(seen)} root publication results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
