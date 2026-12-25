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
    bad.mkdir(exist_ok=True)
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    for module, name, statement, reason in (
        ("ClockSamples", "WrongSide.lean", "exponent (-1) = -18",
         "truncation of a negative one-second lag"),
        ("ClockSamples", "Early.lean", "atLag .fast 25199 = minimum",
         "reaching the difficulty floor one second early"),
        ("ClockSamples", "Stale.lean", "nodeTime 99 99 wordMax = .accept",
         "a timestamp equal to its parent"),
        ("ClientCalculation", "Wrap.lean", "workAdd maxValue 1 = some 0",
         "accepting a wrapped total work"),
    ):
        (bad / name).write_text(
            f"import {module}\nopen Ghost.Clock\nexample : {statement} := by decide\n")
        bridge["must_reject"](bad, name, reason)
    print(f"Checked {len(seen)} header arithmetic results with the node and client.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
