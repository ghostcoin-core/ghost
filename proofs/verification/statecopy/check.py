"""Replay the state-copy proofs, file-backed observations and negative controls."""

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
MODULES = "CopyTypes CopyLayout CopyMaps CopyUpdates CopyHistory CopyProbe CopyRows CopyCases".split()
GENERATED = {"CopyLayout", "CopyRows"}
REQUIRED = {"Ghost.StateCopy." + name for name in (
    "written unrelated prefixCopy nilCopy emptySliceCopy copiedBytes nilDistinct fillAt fillComplete "
    "fillSplit fillPermutation flatExact nestedExact copyExact independentOrder copyOfCopy finiteCopies "
    "freshAccount keptAccount freshSlot keptSlot nilRetained nestedRead updatedHere currentHere "
    "accountOrigin storageOrigin oldValueStays touched differentOrigin differentStaged "
    "noWrites latestWrite readCurrent firstModified originalEntry originRecorded untouched addedKey "
    "overwrittenKey restoreAll restoreCopy independentChildren "
    "numberOfHistories numberOfFrames observedMaps observedChild observedParent"
).split()}


def invoke(work, *args, expected=0):
    run = subprocess.run([*bridge["LEAN"], *args], cwd=work,
                         env={**os.environ, "LEAN_PATH": str(work)}, text=True,
                         capture_output=True, check=False)
    require(run.returncode == expected, f"Unexpected result for {args}.\n{run.stdout}{run.stderr}")
    return run.stdout


def compile_module(work, name, *, changed=False):
    src = name + ".lean"
    if name not in GENERATED:
        shutil.copyfile(HERE / src, work / src)
    elif not changed:
        require((work / src).read_bytes() == (HERE / src).read_bytes(), f"Check {name}")
    log = invoke(work, "-o", name + ".olean", src)
    if not changed:
        print(log, end="", flush=True)
    return bridge["check_axioms"](log, name)


BASE = """
open Ghost.StateCopy
def row : Flat := write emptyRows 2 (some (some [7,8]))
def saved : Nested := write emptyRows 3 (some row)
def sample : Fields := ⟨row,saved,row,saved⟩
def seqs : Orders := ⟨[2],⟨[3],fun _ => [2]⟩,[2],⟨[3],fun _ => [2]⟩⟩
def replica := copyFields sample seqs
"""


def false_claims(work):
    src = "import CopyCases\n" + BASE
    claims = [
        "copyBytes none = some []",
        "copyBytes (some []) = none",
        "copyBytes (some [2,3]) = some [2]",
        "copyFlat row [] 2 = row 2",
        "write row 1 none 2 = none",
        "readNested saved 3 2 = some none",
        "readNested saved 2 3 = some (some [7,8])",
        "readNested (putNested saved 3 5 none) 3 2 = none",
        "replica.accounts 2 = none",
        "readNested replica.storages 3 2 = none",
        "replica.accountsOrigin 2 = some none",
        "readNested replica.storagesOrigin 3 2 = none",
        "accountFirst (some none) (some [7]) = some (some [7])",
        "slotFirst (some (some [9])) none = some none",
        "first (update hashed initial {} (.slot 11 7) (coded 1)) (.slot 11 7) = none",
        "first (update hashed initial {} (.account 11) none) (.account 11) = some none",
        "current hashed initial (update hashed initial {} (.slot 11 4) none) (.slot 11 4) = coded 127",
        "restored hashed initial (update hashed initial {} (.slot 11 7) (coded 1)) (.slot 11 7) = coded 1",
        "observed.map Probe.child = observed.map Probe.parent",
        "observed.map Probe.parent = []",
    ]
    test = "".join(f"example : {claim} := by decide\n" for claim in claims)
    (work / "Refuse.lean").write_text(src + test)
    log = invoke(work, "Refuse.lean", expected=1)
    first = src.count("\n") + 1
    lines = re.findall(r"^Refuse\.lean:(\d+):\d+: error: Tactic .decide. proved that the proposition$",
                       log, re.M)
    require(list(map(int, lines)) == list(range(first, first + len(claims)))
            and log.count(": error:") == log.count("\nis false\n") == len(claims),
            "Expected only false propositions.\n" + log)
    print(f"Rejected {len(claims)} false state-copy claims.")


def changed_layouts(work):
    controls = [
        ("nil_slice", "nilCopy", "copyBytes none = none"),
        ("empty_buffer", "copiedBytes", "copyBytes (some [7]) = some [7]"),
        ("accounts", "copyExact", "replica.accounts 2 = row 2"),
        ("storages", "copyExact", "(replica.storages 3).bind (fun r => r 2) = row 2"),
        ("account_origins", "copyExact", "replica.accountsOrigin 2 = row 2"),
        ("slot_origins", "copyExact", "(replica.storagesOrigin 3).bind (fun r => r 2) = row 2"),
        ("account_guard", "freshAccount", "accountFirst none none = some none"),
        ("slot_guard", "freshSlot", "slotFirst none (some [7]) = some (some [7])"),
    ]
    checks = [f"example : {claim} := by decide\n" for _, _, claim in controls]
    (work / "Witness.lean").write_text("import CopyLayout\n" + BASE + "".join(checks))
    invoke(work, "Witness.lean")
    for (name, theorem, _), check in zip(controls, checks, strict=True):
        bad = work / name
        require((bad / "CopyLayout.lean").read_bytes() != (HERE / "CopyLayout.lean").read_bytes(),
                f"Missing change to {name}")
        shutil.copyfile(work / "CopyTypes.olean", bad / "CopyTypes.olean")
        compile_module(bad, "CopyLayout", changed=True)
        module = "CopyMaps"
        if name.endswith("_guard"):
            compile_module(bad, "CopyMaps", changed=True)
            module = "CopyUpdates"
        src = module + ".lean"
        code = (HERE / src).read_text()
        start = code.index(f"theorem {theorem} ")
        end = code.index("\n\n", start)
        first, last = code[:start].count("\n") + 1, code[:end].count("\n") + 1
        code += BASE
        (bad / src).write_text(code + check)
        log = invoke(bad, src, expected=1)
        witness = code.count("\n") + 1
        errors = re.findall(rf"^{module}\.lean:(\d+):\d+: error: ", log, re.M)
        require(any(first <= int(i) <= last for i in errors)
                and re.search(rf"^{module}\.lean:{witness}:\d+: error: Tactic .decide. proved", log, re.M)
                and "\nis false\n" in log,
                f"Expected rejection of {name} in {theorem} and the witness.\n{log}")
        print(f"Rejected changed {name} in {theorem} and its witness.")


def main(work):
    require(work != HERE, "Use an isolated state copy work directory")
    seen = set()
    for name in MODULES:
        seen.update(compile_module(work, name))
    require(seen == REQUIRED, f"Changed state copy results {sorted(seen ^ REQUIRED)}")
    false_claims(work)
    changed_layouts(work)
    print(f"Checked {len(seen)} state copy results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
