"""Kernel checks for live registration and signature continuity."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "PaymentBytes PaymentWire PaymentTag PaymentProof PaymentExecution PaymentSamples "
    "PaymentExamples "
).split()
REQUIRED = {"Ghost.PaymentBridge." + name for name in (
    "length bytes exactWord shape rowWidth exactFields exactList widths validRows parseFrame "
    "pathExclusive slotAt exactFrame byteCount version atIndex tagExact startWidth foldRows "
    "foldEncoded samePublics selected portEq rootIdentity noOtherNetwork ordered sameWitness "
    "legalRoot count sameIndex checked sameLiveKey selectedScheme afterCutoff allPayments "
    "fullCoverage noExtra frame1 frame2 frame3 frame4 orderedPair positions changed changedMessage "
    "switched "
).split()}


def main(work):
    run([sys.executable, "-B", HERE / "project.py", work], work)
    for name in ("LiveBinding", "RootCursor", "RootCoverage", "PublicBlock"):
        path = work / f"{name}.lean"
        shutil.copyfile(HERE.parent / "registry" / path.name, path)
        out = run([*bridge["LEAN"], "-o", f"{name}.olean", path.name], work,
                  LEAN_PATH=str(work))
        bridge["check_axioms"](out, name)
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
    bridge["reject_examples"](bad, "import PaymentExamples\nopen Ghost Ghost.PaymentBridge\n", (
        ("Swapped", "Registry.accept exampleCheck 12 false root [second,first] = true",
         "swapping two covered payments"),
        ("Omit", "Registry.accept exampleCheck 12 false root [first] = true",
         "a missing second payment"),
        ("Network", "Registry.accept exampleCheck 13 false root [first,second] = true",
         "a different network"),
        ("Stored", "Registry.accept exampleCheck 12 false root [first,{second with recorded := 9}] = true",
         "changing the live key"),
        ("HashAt", "Registry.accept exampleCheck 12 false root [first,{second with hash := 6}] = true",
         "using the preceding transaction hash"),
        ("First", "(raw 12 pair)[94]? = some 7", "preserving only the last transaction hash"),
        ("SameBytes", "raw 12 pair = raw 12 [another,firstRow]",
         "identical frames for different orders"),
        ("Address", "(row firstRow)[19]? = some 5", "placing a key byte in the account field"),
    ))
    print(f"Checked {len(seen)} block payment link results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
