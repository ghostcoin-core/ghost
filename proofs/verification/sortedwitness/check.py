"""Check every sorted reader proof and mutation with the Lean kernel."""

import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "SortedLayout SortedPrefix SortedBase SortedSparse SortedLevels SortedOutput "
    "SortedWork SortedRows SortedCases"
).split()
REQUIRED = {"Ghost.SortedWitness." + name for name in (
    "walkRule distinct denseRule rejectGap room covers markerSelection lengthPut lengthBase "
    "domain stagedBase baseAgreement oldChildren pairOf unchanged firstUse foldMap iteration "
    "widthRule leftSafe finalPair sameRead outputWidth extent parentRange parentValue oneLevel "
    "anyOrder allLevels exactWidth oneRoot fallback allReads readsByOrder indexOrder "
    "everySibling recordOrder recordAt pathSize "
    "recordSize exactOutput refusesRoot acceptsRoot rowsStored totalCells cellBound "
    "lastLevelOnly derivedProbes machineBounds pageCounts upperCounts exercised liveReads "
).split()}


def reject(work, filename):
    result = subprocess.run([*bridge["LEAN"], filename], cwd=work,
                            env={**os.environ, "LEAN_PATH": str(work)},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    require(result.returncode == 1, f"Expected a kernel rejection for {filename}\n{result.stdout}")
    return result.stdout


def false_at(log, name, line):
    loc = rf"^{re.escape(name)}:{line}:\d+: error: Tactic .decide. proved"
    return re.search(loc, log, re.M) and "\nis false\n" in log


def reject_changes(work):
    changes = (
        ("depth", "Nat := 40", "Nat := 39", "SortedLevels", "oneRoot", "height = 40"),
        ("outside", "p ≥ n", "p > n", "SortedPrefix", "denseRule", "outside 3 3 = true"),
        ("row", "p < n", "p ≤ n", "SortedLevels", "sameRead", "inRow 0 0 = false"),
        ("width", "(n+1)/2", "n/2", "SortedLevels", "widthRule", "nextWidth 3 = 2"),
        ("left", " := 2*i\n", " := 2*i+1\n", "SortedLevels", "leftSafe", "left 0 = 0"),
        ("right", " := 2*i+1", " := 2*i", "SortedLevels", "parentValue", "right 0 = 1"),
        ("parent", "i >>> 1", "i >>> 2", "SortedSparse", "pairOf", "parentOf 2 = 1"),
        ("first", " := i <<< 1", " := i <<< 2", "SortedSparse", "oldChildren", "first 1 = 2"),
        ("second", "||| 1", "||| 2", "SortedSparse", "oldChildren", "second 0 = 1"),
        ("sibling", "p ^^^ 1", "p ^^^ 2", "SortedOutput", "everySibling", "sibling 0 = 1"),
        ("step", "p >>> 1", "p >>> 2", "SortedOutput", "everySibling", "step 2 = 1"),
        ("match", "stored = built", "stored ≠ built", "SortedOutput", "refusesRoot",
         "matching 2 1 = false"),
        ("bytes", "payload ++ index", "index ++ payload", "SortedOutput", "recordOrder",
         "witnessBytes [3] [2] [1] = [3,2,1]"),
    )
    original = (work / "SortedLayout.lean").read_text()
    witnesses = [f"example : {entry[-1]} := by decide\n" for entry in changes]
    preamble = "open Ghost.SortedWitness\n"
    (work / "Witness.lean").write_text("import SortedLayout\n" + preamble + "".join(witnesses))
    run([*bridge["LEAN"], "Witness.lean"], work, LEAN_PATH=str(work))
    for (label, old, new, target, theorem, _), witness in zip(changes, witnesses):
        changed = work / label
        layout = (changed / "SortedLayout.lean").read_text()
        require(original.count(old) == 1 and layout == original.replace(old, new),
                f"Unexpected {label} projection")
        # Re-elaborate the dependency chain with a fresh copy of the changed
        # definitions. No compiled unmodified dependency may be reused.
        code = layout
        for module in MODULES[1:]:
            text = (HERE / f"{module}.lean").read_text()
            body = "".join(line for line in text.splitlines(keepends=True)
                           if not line.startswith(("import ", "#print axioms")))
            if module == target:
                start = body.index(f"theorem {theorem} ")
                end = body.index("\n\n", start)
                lo = (code + body[:start]).count("\n") + 1
                hi = (code + body[:end]).count("\n") + 1
                code += body[:end] + "\nend Ghost.SortedWitness\n" + preamble
                break
            code += body
        name = "Changed.lean"
        (changed / name).write_text(code + witness)
        log = reject(changed, name)
        lines = re.findall(r"^Changed\.lean:(\d+):\d+: error: ", log, re.M)
        require(any(lo <= int(line) <= hi for line in lines)
                and false_at(log, name, code.count("\n") + 1),
                f"Expected {label} to fail in {theorem} and its witness\n{log}")
        print(f"Changed {label} projection failed {theorem} and its witness.")


def reject_statements(work):
    prefix = "import SortedCases\nimport SortedWork\nopen Ghost.SortedWitness\n"
    wrong = (
        "uniqueWalk [] [0,1,0] = true",
        "dense [⟨0,0,0,[]⟩, ⟨2,0,1,[]⟩] = true",
        "dense [⟨1,0,0,[]⟩, ⟨0,0,1,[]⟩] = false",
        "view (compact [⟨0,0,0,[]⟩]) 0 = none",
        "get ⟨fun _ _ => 99, fun _ _ _ => 0⟩ 1 [0] 0 = 99",
        "get ⟨fun _ _ => 99, fun _ _ _ => 0⟩ 1 [0] 1 = 0",
        "mask [0,1] 1 = 0",
        "index5 (2^39) = [0,0,0,0,128]",
        "cells 4096 height = 8218",
        "probes 4096 = 180304",
    )
    name = "FalseClaims.lean"
    (work / name).write_text(prefix + "".join(f"example : {claim} := by decide\n" for claim in wrong))
    log = reject(work, name)
    require(log.count("\nis false\n") == len(wrong) and
            all(false_at(log, name, prefix.count("\n") + i + 1) for i in range(len(wrong))),
            f"Expected all false claims to fail by reduction\n{log}")
    print(f"Rejected {len(wrong)} false sorted reader claims.")


def check(work):
    found = set()
    for name in MODULES:
        lean = name + ".lean"
        if name in ("SortedLayout", "SortedRows"):
            require((work / lean).read_bytes() == (HERE / lean).read_bytes(),
                    f"Projection changed for {name}")
        else:
            shutil.copyfile(HERE / lean, work / lean)
        output = run([*bridge["LEAN"], "-o", name + ".olean", lean], work, LEAN_PATH=str(work))
        found.update(bridge["check_axioms"](output, name))
    require(found == REQUIRED, f"Review the checked sorted reader statements {found ^ REQUIRED}")
    reject_changes(work)
    reject_statements(work)
    print(f"Checked {len(found)} sorted reader theorems.")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
