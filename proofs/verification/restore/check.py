"""Kernel checks for private restore arithmetic."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "Parameters WordPair RestoreOperations RestoreCarry RestoreRow RestoreShoup RestoreSwitch "
    "RestoreGrid RestoreStage RestoreIndices ModulusCertificate PublicPeriod PublishedModulus "
    "RestoreRows RestoreSamples "
).split()
REQUIRED = {"Ghost.PIR." + name for name in (
    "constants sizes positive qPositive qFits responseFits joined pairBound fitsSplit recoverPair "
    "determines division fullProduct fullSum belowBase once exactAddition exactSubtraction "
    "lowerInput validProduct exactMultiply reductionInput reduction carrySum highFits addPair "
    "maxTerm columnBound totalBound rowBound eachStep finalFits rowExact rowProduct reset "
    "concatenation factorDefinition factorSafe errorIdentity estimateBelow estimateClose "
    "wrappedDifference exactShoup halfQ shiftWord numeratorBound roundingCarry safeRound "
    "quotientExact nearest roundBound roundedResult roundedAtEnd wholeSize sliceFits gridBound "
    "location distinctCells oneCoordinate exactScale forwardStep backwardStep scaledOutput "
    "nearestUnique onlyWrap orderedBeforeMask transformShape stageBounds distinctGroups "
    "everyCoordinate uniquePair powerChecked testVector fixedCertificate certificatePower testPower "
    "verifiedPeriod different smallPrime coprimeIfAbsent mustBeOne repeats removeMultiple "
    "periodDivides pigeonhole distinct divisorBound prime checkedRows gridEdge maximumSum "
    "edgeProducts firstChange residueAtEnd fullWidth "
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
    (bad / "Single.lean").write_text(
        "import RestoreSamples\nopen Ghost.PIR\n"
        "example : (mul64 (q-1) (q-1)).high = 0 := by decide\n")
    bridge["must_reject"](bad, "Single.lean", "discarding the upper product word")
    (bad / "Narrow.lean").write_text(
        "import RestoreSamples\nopen Ghost.PIR\n"
        "example : maxCols * ((q-1)*(q-1)) < 2^113 := by decide\n")
    bridge["must_reject"](bad, "Narrow.lean", "claiming 113 bits suffice at maximum width")
    (bad / "Round.lean").write_text(
        "import RestoreSamples\nopen Ghost.PIR\n"
        "example : switchModulus (2^21) = 0 := by decide\n")
    bridge["must_reject"](bad, "Round.lean", "truncating at the first rounding transition")
    (bad / "Mask.lean").write_text(
        "import RestoreSamples\nopen Ghost.PIR\n"
        "example : switchModulus (q-1) = response := by decide\n")
    bridge["must_reject"](bad, "Mask.lean", "returning an unmasked response")
    (bad / "Grid.lean").write_text(
        "import RestoreSamples\nopen Ghost.PIR\n"
        "example : gridIndex maxCols (maxRows-1) (maxCols-1) (n-1) = 2^39 := by decide\n")
    bridge["must_reject"](bad, "Grid.lean", "indexing one word beyond the database")
    (bad / "Factor.lean").write_text(
        "import RestoreSamples\nopen Ghost.PIR\n"
        "example : mulShoup (q-1) (q-1) (shoup (q-1)) = 0 := by decide\n")
    bridge["must_reject"](bad, "Factor.lean", "changing a full-width product residue")
    print(f"Checked {len(seen)} restore arithmetic results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
