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
    bridge["reject_examples"](bad, "import LookupExamples\nopen Ghost.Lookup\n", (
        ("Skip", "check afterTwelve (idOf 5) 9 [0,6,9] = true", "silently passing over a copied tag"),
        ("Stop", "check afterTwelve (idOf 5) 9 [0,2] = true", "stopping before the last matching entry"),
        ("Order", "check afterTwelve (idOf 5) 9 [0,6,2,9] = true", "a reordered traversal"),
        ("Duplicate", "check afterTwelve (idOf 5) 9 [0,2,6,9,9] = true", "a repeated last entry"),
        ("Absent", "check afterTwelve (idOf 5) 9 [] = true", "false absence of a repeated tag"),
        ("Missing", "check afterTwelve (idOf 6) 10 [11] = true", "claiming the next higher tag"),
        ("Late", "check afterTwelve (idOf 5) 1 [2,6,9] = true", "starting from a later copy"),
        ("Zero", "check afterTwelve 0 0 [] = true", "a zero tag request"),
        ("Length", "cost [0,2,6,9] = 5328", "ignoring the low witness cost"),
    ))
    print(f"Checked {len(seen)} authenticated lookup results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
