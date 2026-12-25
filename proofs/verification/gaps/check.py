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
    bridge["reject_examples"](bad, "import BorrowExamples\nopen Ghost.Borrow\n", (
        ("Tie", "flags (word 9) (word 9) 0 = 1", "a strict borrow at equality"),
        ("Reversed", "flags (word 12) (word 11) 0 = 1", "a reversed comparison"),
        ("Wrap", "differences (word 0) (word 1) 31 = 0", "zero for the low byte of minus one"),
        ("Short", "flags (word 0) (word 1) 0 = 0", "dropping the last carry across 32 bytes"),
        ("Head", "(encode (word 1) (word 2) (word 3)).last = 1", "a false end marker"),
        ("Tail", "(encode (word 1) (word 2) (word 0)).last = 0", "a skipped sentinel"),
        ("Input", "delta 0 255 1 = -255", "an omitted incoming borrow"),
        ("Mask", "mask (flags (word 0) (word (256^31))) 32 = 1", "reversing the borrow flag order"),
    ))
    print(f"Checked {len(seen)} strict interval results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
