"""Kernel checks for timestamp, ASERT and work arithmetic."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "Schedule Timestamp FixedPoint Elapsed ShiftLaw Target TargetLimits DifficultyOrder "
    "ScheduleLimits HeaderWork WorkAddition LongDivision WideProduct WideWords WideResult "
    "ClientCalculation ClockCase ClockRows ClockSamples "
).split()
REQUIRED = {"Ghost.Clock." + name for name in (
    "driftCheck guardedSub exactTime clientsAgree advancingClock increasing admitsNext strictHistory "
    "heightFits cubicOrder factorOrder rounded maximumPolynomial fitsPolynomial fitsProducts "
    "multiplierRange multiplierRounded lagWidth signedWidth floorRule splitExponent wholeSeconds "
    "rightSigned subFraction maskedFraction exponentOrder positionOrder shifted atZero amountOrder "
    "changeShift double zeros fitsLane constants productRange withinShift betweenShifts "
    "targetMonotone targetRange exactQuotient difficultyOrder clampShift upperClamp exactNodeTarget "
    "exactNarrow clientLane exactClientTarget targetAgreement onTime genesis requiredBound timeOrder "
    "heightOrder earliestLatest atFloor atMaximum floorBoundary ceilingBoundary floorExact "
    "ceilingExact exactLimits requiredNode requiredClient acceptedFields fixedFields rejectOverflow "
    "sumExact minimumWork genesisWork lowCarry addCorrect noWrap reduceOnce divisionStep divided "
    "uintDivision anchorDivision finalDivision withCarry wideValue fullProduct bitLane bitSmall "
    "bitHigh boundedSteps leftWord outside rightWord atBit allLanes narrowFits producedLane "
    "uniqueResult clipResult fromWords clientArithmetic passedValue observedRows observedTimes "
    "measured measuredTime "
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
    (bad / "WrongSide.lean").write_text(
        "import ClockSamples\nopen Ghost.Clock\n"
        "example : exponent (-1) = -18 := by decide\n")
    bridge["must_reject"](bad, "WrongSide.lean", "truncation of a negative one-second lag")
    (bad / "Early.lean").write_text(
        "import ClockSamples\nopen Ghost.Clock\n"
        "example : atLag .fast 25199 = minimum := by decide\n")
    bridge["must_reject"](bad, "Early.lean", "reaching the difficulty floor one second early")
    (bad / "Stale.lean").write_text(
        "import ClockSamples\nopen Ghost.Clock\n"
        "example : nodeTime 99 99 wordMax = .accept := by decide\n")
    bridge["must_reject"](bad, "Stale.lean", "a timestamp equal to its parent")
    (bad / "Wrap.lean").write_text(
        "import ClientCalculation\nopen Ghost.Clock\n"
        "example : workAdd maxValue 1 = some 0 := by decide\n")
    bridge["must_reject"](bad, "Wrap.lean", "accepting a wrapped total work")
    print(f"Checked {len(seen)} header arithmetic results with the node and client.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
