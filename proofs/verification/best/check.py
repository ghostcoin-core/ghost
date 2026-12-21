"""Kernel checks for held branches, work and confirmations."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "ActivePath BranchWalk CommonBranch Selection WorkChoice ConfirmationCount ReceiptDepth "
    "IndexedRoutes AcceptedWork HistoryCost ObservedBranch Replacements BestExamples "
).split()
REQUIRED = {"Ghost.Best." + name for name in (
    "inList readCell anchored atOffset recorded singleHeight indexed sharedPast belowTip tipCell "
    "matchHere missHere correctWalk replaceResult copiedWinner exactCut lastNumber sameLast "
    "appendHead linkedChild retainedIndex orphaned keptExactly distances connected scoreChild stays "
    "extendsTip reorganises winner complete appendRun retainedLinks allBelow mostWork neverInvented "
    "keepsTies firstHeaviest confirmsIff noConfirmation confirmationAt tipHasOne countRange "
    "noOtherAtHeight afterSwitch afterAdmit newOnBest depthExact countedDepth dropping needsNetwork "
    "orphansLoseDepth twoAbove keyInterval follow olderPin ownAncestor suffixSteps workDelta "
    "positiveChild weightedChoice includedOnWinner droppedByWork unchangedLinks unchangedLookup "
    "unchangedDepth unchangedWalk unchangedCost unchangedSelection atPosition links rowValid "
    "checkedExamples replayed replacementDepth exactWalkCosts equalWork "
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
    (bad / "Orphan.lean").write_text(
        "import BestExamples\nopen Ghost.Best\n"
        "example : confirms startCase short 3 = some 1 := by decide\n")
    bridge["must_reject"](bad, "Orphan.lean", "a confirmation retained by height alone")
    (bad / "Tie.lean").write_text(
        "import BestExamples\nopen Ghost.Best\n"
        "example : (admit startCase short [0,1,2,3,4,5,6,8,9,10] 11).change = .replace 1 8 := by decide\n")
    bridge["must_reject"](bad, "Tie.lean", "a longer chain taking over at equal work")
    (bad / "Early.lean").write_text(
        "import BestExamples\nopen Ghost.Best\n"
        "example : settled startCase [0,1,2,3,4] 27 transfer = some true := by decide\n")
    bridge["must_reject"](bad, "Early.lean", "one block above an inclusion counting as two")
    print(f"Checked {len(seen)} client branch and confirmation results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
