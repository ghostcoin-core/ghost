"""Kernel checks for canonical bit encoding."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "BitEquations BitRows CanonicalBits BitPositions BitEncoding BitRoute BitJoin BitSamples "
).split()
REQUIRED = {"Ghost.Bits." + name for name in (
    "step translated bitExact binaryRows prefixBound helperRange helper highPart allFour guardIff "
    "canonical digitBound shiftMask nextMod lowPart wiredLow readBit fromBits given assigned "
    "assignedAux assignedRange recover complete exactReconstruction exactWire exactLow uniqueRow "
    "existenceAndUniqueness inputCorrect enabled disabled onlyBase noTraffic fromMessage expand "
    "sliceBound combine joinEnabled fullRoundTrip atMost smallRoundTrip joinReceived topBit boundary "
    "firstPast singleWire exampleJoin omitted "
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
    (bad / "Top.lean").write_text(
        "import BitSamples\nopen Ghost.Bits\n"
        "example : reconstruction (encode (Ghost.modulus-1)) = 0 := by decide\n")
    bridge["must_reject"](bad, "Top.lean", "wrapping the largest canonical input to zero")
    (bad / "Shift.lean").write_text(
        "import BitSamples\nopen Ghost.Bits\n"
        "example : encode 2 0 = 1 := by decide\n")
    bridge["must_reject"](bad, "Shift.lean", "confusing the first two bit positions")
    (bad / "Past.lean").write_text(
        "import BitSamples\nopen Ghost.Bits\n"
        "example : guardValue (encode Ghost.modulus) % Ghost.modulus = 0 := by decide\n")
    bridge["must_reject"](bad, "Past.lean", "treating the modulus as a canonical input")
    (bad / "Width.lean").write_text(
        "import BitSamples\nopen Ghost.Bits\n"
        "example : join (encode 3) 0 1 = 3 := by decide\n")
    bridge["must_reject"](bad, "Width.lean", "retaining both bits with one wire")
    print(f"Checked {len(seen)} canonical bit results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
