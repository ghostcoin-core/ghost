"""Kernel checks for bundle economics and real node output."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "Schedule Reserve Window Fees Match Outcomes Scan Decision Packing Candidate Limits Observed Examples"
).split()
REQUIRED = {"Ghost.Bundle." + name for name in (
    "refuseEarly failureRestores revertStructural revertSkipped revertShort acceptedState "
    "exactGas committedReceipt invalidRollback finalDecision noPayer insufficient retainedIff "
    "exactReference observedGas observedFees priceUp validQuote ceilingSafe burnCovers "
    "nominalCovered coverIff exactSplit uncut absorbed distinctSizes wireFitsInt "
    "distinctLimits offsetInside disjointBodies counterWidth firstCost enoughForOnlyOne "
    "nonEmptyCount noSecondGroup retainedValueBound exactMatch singleChoice noLongWalk "
    "matchedSplit fromWindows countBodies allSkipped aggregate sumWithinBounds "
    "acceptedCoverage replayOfPacked acceptedBoth enoughSuccesses noDoubleCharge gasCapacity "
    "tight strictCost noReserveWrap noCapacityWrap blockBoundary blockMaximum "
    "fullWireExceedsBlock twoPayments singlePaymentShort abortScan scanMatches "
    "noTentativeWrites windowRange windowBounded lastWindow genesisWindow quoteGrows "
    "nominalExact nominalCeiling nominalMonotone uniquePrice "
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
    (bad / "Skip.lean").write_text(
        "import Examples\nopen Ghost.Bundle\n"
        "def one : Payment Nat := ⟨1, 0, charge 0 firstGas⟩\n"
        "def trace : Trace Nat := [.success one, .skip 2]\n"
        "example : (tryPack ⟨0, blockLimit, 0⟩ true 1 trace).isSome = true := by decide\n")
    bridge["must_reject"](bad, "Skip.lean", "a skipped reveal providing a second payment")
    (bad / "Over.lean").write_text(
        "import Examples\nopen Ghost.Bundle\n"
        "example : reserve 32 ≤ blockLimit := by decide\n")
    bridge["must_reject"](bad, "Over.lean", "a 32nd body under the block limit")
    print(f"Checked {len(seen)} bundle results against the selected node.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
