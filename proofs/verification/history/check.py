"""Kernel checks for branch selection, history movement and write boundaries."""

import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
MODULES = "SyncRules Fork Walk Revert Movement Publish Recovery Trials Observed Differential".split()
GENERATED = {"SyncRules", "Observed"}
REQUIRED = {"Ghost.History." + name for name in (
    "ancestorVerdict commonGenesis incomingGap tieChecksOld sameBelow "
    "followsLinks newestEnd previousEnd storedEnd forwardBounds walkAppends checkedWidth "
    "branchStep branchHead revertOrder revertCount revertPrefix atFork commonRows "
    "staleFirst idempotent normalGrowth oldLinkRequired stoppedBeforeWrites incomingDoesNotReset "
    "forkCut chosenBase appendRange rebuild matchesRebuild "
    "flushContents addBlock staged failedWrite publishedHead publishedPrefix completedPrefix "
    "parentOnError flushFailureWins headerKeepsWrites durablePrefix publishedAsFresh resumeCut resumeSuffix "
    "oneRebuild ordinaryError interruptedReset syncReports walkReports observedOrder"
).split()}


def compile_module(work, name):
    output = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", f"{name}.lean"],
                           work, LEAN_PATH=str(work))
    return bridge["check_axioms"](output, name)


def check_drift(work):
    changed = work / "changed"
    actual = (changed / "SyncRules.lean").read_text()
    expected = (HERE / "SyncRules.lean").read_text().replace("old ≥ cur", "old > cur")
    require(actual == expected, "Expected just the changed tie case in the cursor guard")
    compile_module(changed, "SyncRules")
    shutil.copyfile(HERE / "Fork.lean", changed / "Fork.lean")
    result = subprocess.run([*bridge["LEAN"], "Fork.lean"], cwd=changed, text=True,
                            env={**os.environ, "LEAN_PATH": str(changed)},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    require(result.returncode == 1 and "unsolved goals" in result.stdout
            and "Meeting.incoming) = Meeting.stale" in result.stdout,
            "Expected the cursor proof to reject the changed tie case.\n" + result.stdout)
    print("The cursor proof rejected the extracted change to the tie case.")


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected history modules")
    # Reuse the quota height partition and check it separately from the new results.
    shutil.copyfile(HERE.parent / "quota/HistoryReplay.lean", work / "HistoryReplay.lean")
    require(compile_module(work, "HistoryReplay") == {
        "Ghost.Quota.historyBounds", "Ghost.Quota.historyOrder", "Ghost.Quota.historyPrefix"
    }, "Changed quota replay dependency")
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        source = HERE / path.name
        if name not in GENERATED:
            shutil.copyfile(source, path)
        require(path.is_file() and path.read_bytes() == source.read_bytes(),
                f"Missing or changed history module {name}")
        seen.update(compile_module(work, name))
    require(REQUIRED == seen, f"Changed history results {sorted(REQUIRED ^ seen)}")
    check_drift(work)
    bad = work / "negative"
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    for name, claim in (
        ("Tie", "ancestor (fun _ => 0) (fun _ => 1) (fun _ => false) 3 3 = .incoming"),
        ("Shared", "ancestor id id (fun _ => true) 5 3 = .found 2"),
        ("Endpoint", "endNumber 10 256 0 = 11"),
        ("Fork", "(revertHeads id 2 5).getLast? = some (block id 1)"),
        ("Marked", "route id id 2 2 {marked := false} (fun _ => true) = .same"),
        ("Parent", "(publish [] {pending := [⟨1,0⟩]} .records 1).rows = []"),
        ("Write", "(publish [] {pending := [⟨1,0⟩]} .records 0).status = .records"),
        ("Header", "(publish [] {pending := [⟨1,0⟩]} .header 1).rows ≠ []"),
    ):
        test = f"Wrong{name}.lean"
        (bad / test).write_text(
            f"import Differential\nopen Ghost.History\nexample : {claim} := by decide\n")
        bridge["must_reject"](bad, test, claim)
    print(f"Checked {len(seen)} history results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
