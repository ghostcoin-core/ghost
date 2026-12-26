"""Check path history theorems and the compiled recovery evidence."""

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
MODULES = (
    "HistoryValues HistoryWire HistoryBytes HistoryLayout HistoryCodec DeltaValues DeltaRules "
    "DeltaRestore RecoveryRules Recovery RecoveryGuards HistoryTrim HistoryTrials HistoryObserved HistoryChecks"
).split()
GENERATED = {"HistoryWire", "HistoryLayout", "DeltaRules", "RecoveryRules", "HistoryObserved"}
REQUIRED = {"Ghost.PathRecovery." + name for name in (
    "slotStep slotRestoration erasedSlots rowRestoration orderedAfter orderedUnique suffixDelta "
    "restoreRows permutationDelta sameIteration applyDelta beSize beRead leading remainder "
    "accountSize slotSize accountBack slotBack joinedSize pieces unpack metadataSize metadataBack "
    "archiveBack flagsObserved tablesObserved framesObserved candidatesObserved recoveryObserved "
    "reversedObserved slotCount accountCount slotsBack ownerSlots entriesBack slotFits rowFits "
    "historyBack freezerIndex reversePermutes singleParent scanAppend scanAll reachable reversed "
    "recoverParent sameParent scanIff canRecover batchBounds diskMismatch incomplete noPastZero "
    "noPost noForeignSlot storageMismatch wrongWorld checkedWorld checkedDisk checkedWalk "
    "eraseExact chainHeaders retainedTarget aboveTarget trimRange closedRecovery"
).split()}


def compile_module(work, name, source=HERE):
    path = work / f"{name}.lean"
    original = source / path.name
    if name not in GENERATED:
        shutil.copyfile(original, path)
    require(path.read_bytes() == original.read_bytes(), f"Changed history module {name}")
    output = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                           work, LEAN_PATH=str(work))
    return bridge["check_axioms"](output, name)


def rejected(work, name):
    result = subprocess.run([*bridge["LEAN"], name], cwd=work, text=True,
                            env={**os.environ, "LEAN_PATH": str(work)},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    require(result.returncode == 1, f"Expected Lean to reject {name}, got {result.stdout}")
    return result.stdout


def drift(work):
    changed = work / "modified"
    original = (HERE / "HistoryWire.lean").read_text()
    actual = (changed / "HistoryWire.lean").read_text()
    require(actual == original.replace("accountWidth : Nat := 33", "accountWidth : Nat := 34"),
            "Expected exactly a change of the account index width")
    shutil.copyfile(work / "HistoryValues.olean", changed / "HistoryValues.olean")
    compile_module(changed, "HistoryWire", changed)
    shutil.copyfile(HERE / "HistoryBytes.lean", changed / "HistoryBytes.lean")
    log = rejected(changed, "HistoryBytes.lean")
    require(log.count("error:") == 1 and "Tactic `rfl` failed" in log
            and "⊢ addressWidth + 1 + 4 + 4 + 4 = accountWidth" in log,
            f"Expected accountSize to reject a changed index width, got {log}")
    print("The index size theorem rejected the altered Go field width.")


def negatives(work):
    # Use one kernel invocation. Require a separate decision failure at
    # every expected source line so a syntax error cannot count as evidence.
    setup = """import RecoveryGuards
open Ghost.PathRecovery
def headRow : Meta := ⟨2,3,8,[]⟩
def recRow : Entry := ⟨1,[8],[⟨7,[9]⟩]⟩
def onDisk := writeHistory ⟨headRow,[recRow]⟩
def op : Operations := ⟨fun _ => some 1,fun s => if (s 7).isEmpty then 0 else 1,fun _ => 2⟩
def blank : Image := fun _ => none
def current : Disk := ⟨2,3,blank⟩
def failure {α : Type} : Except Error α → Option Error
  | .ok _ => none
  | .error e => some e
"""
    claims = (
        "position 1 = 1",
        "(nodeTrim 1 4 0 (fun _ => none) []).isSome = true",
        "(nodeTrim 1 4 5 (fun _ => none) []).isSome = true",
        "batchSize 10001 = 10001",
        "getMeta [1] = some headRow",
        "(getAccount (putAccount ⟨1,2,3,4,5⟩)).first = 5",
        "(getSlot (putSlot ⟨7,8,9⟩)).offset = 8",
        "(readHistory (writeHistory ⟨headRow,[]⟩)).isSome = true",
        "(readHistory (writeHistory ⟨headRow,[recRow,recRow]⟩)).isSome = true",
        "(readSlots 0 0 0 0 1 [⟨0,0,0⟩] []).isSome = true",
        "(readSlots 0 1 0 0 1 [⟨1,0,0⟩] []).isSome = true",
        "(readSlots 0 0 0 0 1 [⟨1,0,1⟩] []).isSome = true",
        "(readSlots 0 0 0 0 1 [⟨1,1,0⟩] []).isSome = true",
        "nodeSlots (fun _ => [7]) [⟨7,[]⟩] 7 = [7]",
        "failure (nodeDelete op none []) = none",
        "failure (nodeDelete op (some ⟨[2],emptyStorage⟩) recRow.slots) = none",
        "failure (nodeUpdate op none {recRow with slots := []}) = none",
        "failure (nodeApply op 3 blank []) = none",
        "failure (nodeRevert op current {headRow with root := 1} []) = none",
        "failure (nodeRevert op current {headRow with incomplete := [0]} []) = none",
        "failure (nodeRevert op {current with id := 0} headRow []) = none",
        "recoverable 2 none 2 [onDisk] = true",
        "recoverable 2 (some 1) 1 [] = true",
        "recoverable 9 (some 1) 2 [onDisk] = true",
        "recoverable 2 (some 1) 3 [onDisk] = true",
    )
    test = "WrongPath.lean"
    (work / test).write_text(setup + "".join(f"example : {c} := by decide\n" for c in claims))
    log = rejected(work, test)
    first = len(setup.splitlines()) + 1
    failures = re.findall(r"^WrongPath\.lean:(\d+):\d+: error: Tactic `decide` proved that the proposition",
                          log, re.MULTILINE)
    require(sorted(map(int, failures)) == list(range(first, first + len(claims)))
            and log.count("error:") == log.count("is false") == len(claims),
            f"Unexpected negative path result {log}")
    print(f"Rejected {len(claims)} false path history claims.")


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected history modules")
    seen = set()
    for name in MODULES:
        seen.update(compile_module(work, name))
    require(REQUIRED == seen, f"Changed history results {sorted(REQUIRED ^ seen)}")
    drift(work)
    negatives(work)
    print(f"Checked {len(seen)} path recovery results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
