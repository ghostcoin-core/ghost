"""Kernel checks for private restore limits."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "BudgetRows CountRows BoundedRead SnapshotCount QuotaPolicy RestoreGate Persistence HistoryReplay QuotaWindow ProbeLimit "
    "BudgetExamples "
).split()
REQUIRED = {"Ghost.Quota." + name for name in (
    "production midpoint halves wordSafety finished alwaysBounded searchCorrect counts readBound "
    "readErrorStops firstFailure noScan defaultOff optIn budgetWord fits maximal total failClosed "
    "rejectUnreadable remaining exactly contained rejectFull safeSub four boundedAnchor "
    "currentAnchor workerRange exclusive busy freeAfter publishIff discarded waits replacement "
    "disabledDuringWait activeLatest initial increment boundedDebit boundedStep boundedTrace "
    "clientMap malformed fullDenies rechecks staleReservation admittedOne resetClears stableFuel "
    "unlimited uniqueProbe measuredCounts measuredRoom measuredAnchors maxBudget smallestBudget "
    "fullRange stopWindow stopBound importCoverage historyBounds historyOrder historyPrefix "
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
    (bad / "Empty.lean").write_text(
        "import BudgetExamples\nopen Ghost.Quota\n"
        "example : (countAt (fun _ => .missing) 0).positions.length = 32 := by decide\n")
    bridge["must_reject"](bad, "Empty.lean", "one too few probes")
    (bad / "Extra.lean").write_text(
        "import BudgetExamples\nopen Ghost.Quota\n"
        "example : admit 65 [some 2,some 3,some 3,some 3] = some 0 := by decide\n")
    bridge["must_reject"](bad, "Extra.lean", "one record over the reservation")
    (bad / "Rollover.lean").write_text(
        "import BudgetExamples\nopen Ghost.Quota\n"
        "example : (admit maximum [some capacity]).isSome = true := by decide\n")
    bridge["must_reject"](bad, "Rollover.lean", "acceptance after tree rollover")
    (bad / "NoFlag.lean").write_text(
        "import BudgetExamples\nopen Ghost.Quota\n"
        "example : startup true 0 = .on 0 := by decide\n")
    bridge["must_reject"](bad, "NoFlag.lean", "restore enabled by default")
    (bad / "Stale.lean").write_text(
        "import BudgetExamples\nopen Ghost.Quota\n"
        "example : (publish ⟨some 4,none⟩ (some 0) .unavailable).current = some 4 := by decide\n")
    bridge["must_reject"](bad, "Stale.lean", "retention after a failed update")
    (bad / "Shared.lean").write_text(
        "import BudgetExamples\nopen Ghost.Quota\n"
        "example : (step 2 3 ⟨3,[0]⟩ (.validated 1 1 true)).total = 4 := by decide\n")
    bridge["must_reject"](bad, "Shared.lean", "shared cap exceeded")
    (bad / "Anchor.lean").write_text(
        "import BudgetExamples\nopen Ghost.Quota\n"
        "example : anchor 19 = 20 := by decide\n")
    bridge["must_reject"](bad, "Anchor.lean", "a future anchor")
    (bad / "Import.lean").write_text(
        "import Persistence\nopen Ghost.Quota\n"
        "example : 40 ∉ stopHeights false true 59 := by decide\n")
    bridge["must_reject"](bad, "Import.lean", "omitting the anchor during offline import")
    (bad / "Past.lean").write_text(
        "import Persistence\nopen Ghost.Quota\n"
        "example : 39 ∈ stopHeights true true 59 := by decide\n")
    bridge["must_reject"](bad, "Past.lean", "writing outside the current restore interval")
    (bad / "Top.lean").write_text(
        "import HistoryReplay\nopen Ghost.Quota\n"
        "example : (historyWalk 8 ⟨2^64-3,2⟩).getLast? = some 0 := by decide\n")
    bridge["must_reject"](bad, "Top.lean", "wrapping the last history height")
    (bad / "Mixed.lean").write_text(
        "import HistoryReplay\nopen Ghost.Quota\n"
        "example : (historyWrites [] [⟨1,true⟩,⟨2,false⟩,⟨3,true⟩]).length = 1 := by decide\n")
    bridge["must_reject"](bad, "Mixed.lean", "batching a populated block with its neighbors")
    print(f"Checked {len(seen)} bounded restore results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
