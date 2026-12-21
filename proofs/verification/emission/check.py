"""Kernel checks for reward arithmetic and real node output."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "Recipe Rewards Bounds Rounding Monotone Halving Order Supply MachineReward Observed Samples"
).split()
REQUIRED = {"Ghost.Emission." + name for name in (
    "bounded oneProduct fixedProduct resultProduct topScale fractionBound safeSubtraction "
    "safeRound innerLower zeroPhase shiftFits allShifts decayFormula decayBound atTail "
    "beforeCap acrossPeriods shiftMatches stepMatches countDown machineMatches wordAgreement "
    "innerChange outerChange withinPeriod firstFraction lastFraction neverBelowHalf "
    "firstReward tailFromSix higherQuotient payoutOrder noIncrease genesisAndFirst interval "
    "profiles constants usable separated productOrder fixedChange integerChange recorded "
    "tailPair exactFloor issuanceStep issuedBounds issuanceWidth tailExact fixedGrowth "
    "strictlyIssued permanentFloor "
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
    (bad / "EarlyTail.lean").write_text(
        "import Samples\nopen Ghost.Emission\n"
        "example : reward .fast (tailHeight .fast - 1) = floorReward .fast := by decide\n")
    bridge["must_reject"](bad, "EarlyTail.lean", "the floor one block early")
    (bad / "Genesis.lean").write_text(
        "import Samples\nopen Ghost.Emission\n"
        "example : reward .slow 0 = initial .slow := by decide\n")
    bridge["must_reject"](bad, "Genesis.lean", "a block subsidy at genesis")
    print(f"Checked {len(seen)} issuance results against the selected node.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
