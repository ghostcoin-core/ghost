"""Kernel checks for lookup witnesses and complete match lists."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "LookupKey LookupHistory LookupLow LookupMember LookupRead LookupBound LookupSamples "
    "LookupReplay LookupExamples "
).split()
REQUIRED = {"Ghost.Lookup." + name for name in (
    "tagKey posKey boundedKey orderKey separates orderTag tagMono destination shadow linked "
    "noOmission canonical zeroLink indexPosition existsLow ifPresent firstExact absent answer member "
    "existsMember memberUnique nextEntry firstLater adjacent last deterministic allLater ordered "
    "complete exactlyOnce consistent readFrom canFinish fixedProof noMatches orderedEq appended "
    "unchanged independentOfHistory reflected baseHistory replay observed walkOK checkOK finalState "
    "copies positions missing high bytesUsed "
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
    (bad / "Skip.lean").write_text(
        "import LookupExamples\nopen Ghost.Lookup\n"
        "example : check afterTwelve (idOf 5) 9 [0,6,9] = true := by decide\n")
    bridge["must_reject"](bad, "Skip.lean", "silently passing over a copied tag")
    (bad / "Stop.lean").write_text(
        "import LookupExamples\nopen Ghost.Lookup\n"
        "example : check afterTwelve (idOf 5) 9 [0,2] = true := by decide\n")
    bridge["must_reject"](bad, "Stop.lean", "stopping before the last matching entry")
    (bad / "Order.lean").write_text(
        "import LookupExamples\nopen Ghost.Lookup\n"
        "example : check afterTwelve (idOf 5) 9 [0,6,2,9] = true := by decide\n")
    bridge["must_reject"](bad, "Order.lean", "a reordered traversal")
    (bad / "Duplicate.lean").write_text(
        "import LookupExamples\nopen Ghost.Lookup\n"
        "example : check afterTwelve (idOf 5) 9 [0,2,6,9,9] = true := by decide\n")
    bridge["must_reject"](bad, "Duplicate.lean", "a repeated last entry")
    (bad / "Absent.lean").write_text(
        "import LookupExamples\nopen Ghost.Lookup\n"
        "example : check afterTwelve (idOf 5) 9 [] = true := by decide\n")
    bridge["must_reject"](bad, "Absent.lean", "false absence of a repeated tag")
    (bad / "Missing.lean").write_text(
        "import LookupExamples\nopen Ghost.Lookup\n"
        "example : check afterTwelve (idOf 6) 10 [11] = true := by decide\n")
    bridge["must_reject"](bad, "Missing.lean", "claiming the next higher tag")
    (bad / "Late.lean").write_text(
        "import LookupExamples\nopen Ghost.Lookup\n"
        "example : check afterTwelve (idOf 5) 1 [2,6,9] = true := by decide\n")
    bridge["must_reject"](bad, "Late.lean", "starting from a later copy")
    (bad / "Zero.lean").write_text(
        "import LookupExamples\nopen Ghost.Lookup\n"
        "example : check afterTwelve 0 0 [] = true := by decide\n")
    bridge["must_reject"](bad, "Zero.lean", "a zero tag request")
    (bad / "Length.lean").write_text(
        "import LookupExamples\nopen Ghost.Lookup\n"
        "example : cost [0,2,6,9] = 5328 := by decide\n")
    bridge["must_reject"](bad, "Length.lean", "ignoring the low witness cost")
    print(f"Checked {len(seen)} authenticated lookup results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
