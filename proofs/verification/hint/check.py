"""Kernel checks for signature hint arithmetic."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "HintValues HintEquations HintFields HintArithmetic HintDecompose HintCorrect HintPacking "
    "HintOutput HintAssign HintCells HintExistence HintRow "
).split()
REQUIRED = {"Ghost.Hint." + name for name in (
    "fieldProduct bitRange wrapRange width Valid.bit Valid.fields highBound lowBound resultBound "
    "lastFlag upperBound lowerBound beforeReduction inputRange signFlag signedDistance rawRange "
    "reduced correction residue topCase normalCase parameters centeredUnique parts standard beyond "
    "below matchesDecompose useHintAgreement incomingExact matchesNative canonicalInput "
    "sameHintResult hintResidue resultFits packSplit localPack resultAt byGroup fromLimbs oneLane "
    "selectedBits allResults chosenBit howMany streamBits limbFits packedFits combined "
    "uniquelyPacked extractedLimbs noHints clearHints reciprocalTable inverseCell unwrappedRange "
    "validOffset validDistance distanceIdentity edgeIdentity correctionIdentity resultIdentity "
    "correctionField assignment enabledAssignment digitBit bitSum restore writtenBits writtenField "
    "writtenAssertions readWritten validEncoding honest everyCoefficient cellsDetermine sameCells "
    "slice realize packedSpecification tie edgeCase signs upperEdge "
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
    (bad / "Tie.lean").write_text(
        "import HintRow\nopen Ghost.Hint\n"
        "example : decompose half = (1,-half) := by decide\n")
    bridge["must_reject"](bad, "Tie.lean", "rounding the midpoint up")
    (bad / "End.lean").write_text(
        "import HintRow\nopen Ghost.Hint\n"
        "example : decompose (q-1) = (0,0) := by decide\n")
    bridge["must_reject"](bad, "End.lean", "forgetting the last coefficient adjustment")
    (bad / "Sign.lean").write_text(
        "import HintRow\nopen Ghost.Hint\n"
        "example : useHint 1 0 = 1 := by decide\n")
    bridge["must_reject"](bad, "Sign.lean", "rounding a zero low part upwards")
    (bad / "Last.lean").write_text(
        "import HintRow\nopen Ghost.Hint\n"
        "example : useHint 0 (q-1) = 44 := by decide\n")
    bridge["must_reject"](bad, "Last.lean", "reporting the unreduced high part")
    (bad / "Count.lean").write_text(
        "import HintRow\nopen Ghost.Hint\n"
        "example : bitCount (fun _ => 1) 8 = 7 := by decide\n")
    bridge["must_reject"](bad, "Count.lean", "dropping the eighth hint from the count")
    print(f"Checked {len(seen)} signature hint results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
