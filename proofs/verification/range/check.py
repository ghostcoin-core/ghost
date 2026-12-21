"""Kernel checks for header position and work."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "RangeTags PeakLayout SelectPeak NodeFormat RangeBinding BagPeaks PeakPath CheckedWork RangeRoot "
    "PathShape VerifyRange IndexBinding PerfectPeak RangeForest AuthenticWork WorkIntervals "
    "RangeExistence CanonicalRange RangeStack StackCarry BuildRange CheckedRoot RangeUniqueness "
    "ForestLog LoggedRoot RangeCost RangeSamples "
).split()
REQUIRED = {"Ghost.Range." + name for name in (
    "appendSize bitTest covered totalLeaves peakLimit descending nonempty found firstCover onePeak "
    "partition locateExact safePosition sizeOfBE bytesOnly readBE unambiguous nodeSize distinctTags "
    "shape unpack subsetBinds headBind joint recoverRoot childrenFit recoverPair recoverLeaf "
    "weightCons weightAppend sumBag bagSafe samePeaks level direction stepWork climbWork leftBound "
    "stepBind sameLeaf exactClimb sumExact innerFits bagWeight runExact bagUnique openingCount parts "
    "whole fullCount exactShape fullWeight includesWork boundedPeak fullNotEmpty evaluateExact "
    "verification withinTotal noOverflow inserted sameRange pathBinding headerAtIndex perfectLayout "
    "peakStep workStep leafPath forestLayout splitForest inTree positionExists authenticPosition "
    "rootCount inclusion weightMonotone nextWeight disjointWork onePoint perfectExists forestExists "
    "rangeExists pointExists verifiedPoint below uniqueHeights canonical snocForest snocOrder "
    "stacking topLevels peakStack addTree carryOK carrySuccess appended addSafe addSuccess built "
    "restart fromForest checkedRoot emptyRange stackPosition fixedTree fixedForest fullMatchesPeaks "
    "treeRecorded forestRecorded recordedTree recordedForest boundTree boundForest leafLayout "
    "logExistence logCorrect leafEquality sequenceBinding stackCost incrementCost joinsLength "
    "allCalls allPositions threePeaks middleWork lastWork wrongCount extraSibling wrongRoot "
    "addingOne maxWork stackExample allThirteen wouldOverflow wouldOverflowBag "
).split()}


def main(work):
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        source = HERE / path.name
        if not path.exists():
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"{name} differs from the checked range source")
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", path.name], work,
                     LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, name))
    require(REQUIRED == seen, f"Changed kernel results {sorted(REQUIRED ^ seen)}")
    bad = work / "negative"
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    (bad / "NoPrior.lean").write_text(
        "import RangeSamples\nopen Ghost.Range\n"
        "example : verify demoHash 0 11 (piece 12) thirteen = some ⟨30,91⟩ := by decide\n")
    bridge["must_reject"](bad, "NoPrior.lean", "prior work omitting the first peak")
    (bad / "WrongIndex.lean").write_text(
        "import RangeSamples\nopen Ghost.Range\n"
        "example : verify demoHash 0 13 (piece 13) finalSlot = some ⟨78,91⟩ := by decide\n")
    bridge["must_reject"](bad, "WrongIndex.lean", "a leaf at the exclusive upper bound")
    (bad / "Wrap.lean").write_text(
        "import RangeSamples\nopen Ghost.Range\n"
        "example : verify demoHash 0 0 (piece 1) badWork = some ⟨0,0⟩ := by decide\n")
    bridge["must_reject"](bad, "Wrap.lean", "wrapping the total work back to zero")
    (bad / "Reverse.lean").write_text(
        "import RangeSamples\nopen Ghost.Range\n"
        "example : tips (build demoHash items) = [piece 13,piece 42,piece 36] := by decide\n")
    bridge["must_reject"](bad, "Reverse.lean", "bagging stack entries in reverse peak order")
    print(f"Checked {len(seen)} header position and work results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
