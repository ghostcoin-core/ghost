"""Kernel checks for signature expansion arithmetic."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "ExpandEquations CandidateBits CandidateTest CandidateState ExpansionRow ExpansionMatrix "
    "MatrixOrder MatrixOutputs MatrixInput MatrixBinding ExpansionPadding ExpansionExamples "
).split()
REQUIRED = {"Ghost.Expand." + name for name in (
    "bitField sameResidue isProduct equalsOne Correct.bit lowRange candidateRange lowFlag "
    "partialProduct finalProduct allSet gap cutoffExact takeWhileOpen actionBit start State.binary "
    "State.openIff State.doneIff lastIndex closed selected flagStep nextState stutter accept "
    "ValidRow.step firstRow lastRow alongRow rowCountExact finishedRow completedStaysDone "
    "completedDoesNotSend padded parameters rowMajor positionStep positionOpen Matrix.startState "
    "Matrix.progress Matrix.within Matrix.starts Matrix.indexExact Matrix.enough countLength "
    "monotone strict locate Matrix.atIndex Matrix.counts Matrix.notSent Matrix.sent Matrix.inOrder "
    "Matrix.wireUnique Matrix.everyWire Matrix.onlyThese Matrix.noTail Matrix.noOversize "
    "Matrix.skipBudget incomplete decode maskedBytes recoverBits ValidRow.data laneBounds sameInputs "
    "sameCandidates sequence progressSame sameSelection matchingTraffic pointsTo actualOutputs "
    "paddingField padHead padBody padProduct padLow padAuxiliaries padProgress validPadStep "
    "generatedPad emptyPadding largest firstExcluded unusedHigh finalSlot finalProgress laneCount "
).split()}


def main(work):
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        source = HERE / path.name
        if not path.exists():
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"{name} differs from the extracted equations")
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", path.name], work,
                     LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, name))
    require(REQUIRED == seen, f"Changed kernel results {sorted(REQUIRED ^ seen)}")
    bad = work / "negative"
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    (bad / "Inclusive.lean").write_text(
        "import ExpansionExamples\nopen Ghost.Expand\n"
        "example : value (readAt (boundary true) 0) < cutoff := by decide\n")
    bridge["must_reject"](bad, "Inclusive.lean", "including the first out-of-range coefficient")
    (bad / "Top.lean").write_text(
        "import ExpansionExamples\nopen Ghost.Expand\n"
        "example : value (readAt (boundary false) 0) = cutoff - 1 + 8388608 := by decide\n")
    bridge["must_reject"](bad, "Top.lean", "retaining the ignored high bit")
    (bad / "Done.lean").write_text(
        "import ExpansionExamples\nopen Ghost.Expand\n"
        "example : complete 255 = 1 := by decide\n")
    bridge["must_reject"](bad, "Done.lean", "ending with only 255 coefficients")
    (bad / "Pad.lean").write_text(
        "import ExpansionExamples\nopen Ghost.Expand\n"
        "example : (candidateMessage padding blank 7).2.2 = 1 := by decide\n")
    bridge["must_reject"](bad, "Pad.lean", "sending the final padding coefficient")
    (bad / "Budget.lean").write_text(
        "import ExpansionExamples\nopen Ghost.Expand\n"
        "example : rowCount * 8 - capacity = 25 := by decide\n")
    bridge["must_reject"](bad, "Budget.lean", "leaving space for a twenty-fifth rejection")
    print(f"Checked {len(seen)} signature expansion results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
