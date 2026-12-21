"""Kernel checks for strict marker intervals in both proof libraries."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "ByteSubtract OpenGap SignedDigit UniqueNeighbor BorrowRows BorrowExamples "
).split()
REQUIRED = {"Ghost.Borrow." + name for name in (
    "suffixBit asFlag isSmall canonicalBit fits constructed forced uniqueFlag uniqueDigit borrowIff "
    "zeroBytes checked flagExact realize exactInterval forcedWitness unique signedStep signedDigit "
    "represent roundTrip ownerIff iffUnused noWitness oneWitness unusedHasUnique dichotomy dataRows "
    "necessaryRows terminalExact realGap realEnd rejectEqual vectors0 vectors1 vectors2 vectors3 "
    "vectors4 vectors5 vectors6 vectors7 vectors8 vectors9 vectors10 "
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
    (bad / "Tie.lean").write_text(
        "import BorrowExamples\nopen Ghost.Borrow\n"
        "example : flags (word 9) (word 9) 0 = 1 := by decide\n")
    bridge["must_reject"](bad, "Tie.lean", "a strict borrow at equality")
    (bad / "Reversed.lean").write_text(
        "import BorrowExamples\nopen Ghost.Borrow\n"
        "example : flags (word 12) (word 11) 0 = 1 := by decide\n")
    bridge["must_reject"](bad, "Reversed.lean", "a reversed comparison")
    (bad / "Wrap.lean").write_text(
        "import BorrowExamples\nopen Ghost.Borrow\n"
        "example : differences (word 0) (word 1) 31 = 0 := by decide\n")
    bridge["must_reject"](bad, "Wrap.lean", "zero for the low byte of minus one")
    (bad / "Short.lean").write_text(
        "import BorrowExamples\nopen Ghost.Borrow\n"
        "example : flags (word 0) (word 1) 0 = 0 := by decide\n")
    bridge["must_reject"](bad, "Short.lean", "dropping the last carry across 32 bytes")
    (bad / "Head.lean").write_text(
        "import BorrowExamples\nopen Ghost.Borrow\n"
        "example : (encode (word 1) (word 2) (word 3)).last = 1 := by decide\n")
    bridge["must_reject"](bad, "Head.lean", "a false end marker")
    (bad / "Tail.lean").write_text(
        "import BorrowExamples\nopen Ghost.Borrow\n"
        "example : (encode (word 1) (word 2) (word 0)).last = 0 := by decide\n")
    bridge["must_reject"](bad, "Tail.lean", "a skipped sentinel")
    (bad / "Input.lean").write_text(
        "import BorrowExamples\nopen Ghost.Borrow\n"
        "example : delta 0 255 1 = -255 := by decide\n")
    bridge["must_reject"](bad, "Input.lean", "an omitted incoming borrow")
    (bad / "Mask.lean").write_text(
        "import BorrowExamples\nopen Ghost.Borrow\n"
        "example : mask (flags (word 0) (word (256^31))) 32 = 1 := by decide\n")
    bridge["must_reject"](bad, "Mask.lean", "reversing the borrow flag order")
    print(f"Checked {len(seen)} strict interval results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
