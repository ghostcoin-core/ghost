"""Check the iterator and scheduling proofs and their negative controls."""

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
LEAN = bridge["LEAN"]
MODULES = (
    "IterationSpec IterationLayout IterationStep IterationCache IterationTrace "
    "IterationForward IterationPrefix IterationFixtures IterationRows IterationCases"
).split()
REQUIRED = {"Ghost.Iteration." + name for name in (
    "stepPasses bodyCalledIff headerFailure cleanHeader peekOnlyHeader "
    "startAtZero cachedPrefix exhaustedCache fetchAt fetchIdempotent cacheLookup "
    "peekAt nextAt missingResult peekEnd nextEnd readsBeforeStart readsAfterNext "
    "readsPastEnd firstNonempty referenceStep traceExact fromStart repeatedPeeks offsetExact "
    "scheduleIff errorBypassesRecovery emptyBypassesRecovery recoverBeforePublish "
    "forwardPrefix orderedHandoff publishedExact requestsExact fitsOutputBuffer "
    "deliveredStep pendingAfterStop scheduleAndIterate taskFormula taskSlotInRange taskBounds taskCoordinates taskPartition "
    "traceAfter scanSuffix consumePublished noExtraReply observedIterator observedForwarding"
).split()}


def compile_module(work, name):
    path = work / f"{name}.lean"
    if name not in ("IterationLayout", "IterationRows"):
        shutil.copyfile(HERE / path.name, path)
    output = bridge["run"]([*LEAN, "-o", f"{name}.olean", path.name], work, LEAN_PATH=str(work))
    return bridge["check_axioms"](output, name)


def reject(work, name):
    result = subprocess.run([*LEAN, name], cwd=work, env={**os.environ, "LEAN_PATH": str(work)},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
    require(result.returncode == 1, f"Unexpected result for {name}.\n" + result.stdout)
    return result.stdout


def false_statements(work):
    claims = (
        ("validating a failed header", "(step (fun _ : Nat => some 2) 0 (some 9)).bodyCalled = true"),
        ("overwriting a header failure", "(step (fun _ : Nat => some 2) 0 (some 9)).error = some 2"),
        ("skipping a failed body", "(step (fun _ : Nat => some 2) 0 none).error = none"),
        ("validating on peek", "(inspectHeader (none : Option Nat)).bodyCalled = true"),
        ("advancing on peek",
         "(run (fun _ : Nat => some 2) [1] (start [some 1]) .peek).map (fun r => r.1.offset) = some 1"),
        ("consuming twice", "(fetch (fetch (start [some 1, some 2]))).queue = []"),
        ("reading a missing result", "(run (fun _ : Nat => some 2) [1] (start []) .next).isSome"),
        ("current before start", "current [1] (start [some 1]) = some 1"),
        ("losing the last previous header", "previous [1, 2] (stateAt [some 1, none] 3 false) = none"),
        ("wrong first block", "first [1, 2] (by decide) = 2"),
        ("dropping the sentinel", "processed (stateAt [some 1] 2 false) = 1"),
        ("recovering failed headers", "schedules 8 (some 1) = true"),
        ("recovering an empty block", "schedules 0 (none : Option Nat) = true"),
        ("publishing before recovery",
         "frame 3 id (2, (none : Option Nat)) = [.received 2 none, .publish none, .recover 3 2]"),
        ("swapping results",
         "published (forward 3 id 2 [(1, none), (2, some 7)]) = [some 7, none]"),
        ("forwarding beyond stop", "published (forward 3 id 0 [(1, some 7)]) = [some 7]"),
        ("checking the same transaction twice", "taskSlot 2 0 1 = taskSlot 2 1 1"),
        ("missing the final task", "taskCount 3 9 = 2"),
        ("extra reply after cancellation",
         "(trace (fun _ : Nat => some 2) [1, 2] (start [some 1]) [.peek, .next, .peek]).isSome"),
    )
    test = work / "Refuse.lean"
    test.write_text("import IterationCases\nopen Ghost.Iteration\n" + "".join(
        f"example : {claim} := by decide\n" for _, claim in claims))
    log = reject(work, test.name)
    lines = re.findall(r"^Refuse\.lean:(\d+):\d+: error: Tactic .decide. proved that the proposition$",
                       log, re.M)
    require(log.count(": error:") == log.count("\nis false\n") == len(claims),
            "Expected false proposition diagnostics only.\n" + log)
    for line, (reason, _) in enumerate(claims, 3):
        require(str(line) in lines, f"Expected rejection of {reason}.\n" + log)
    print(f"The kernel rejected {len(claims)} false claims about iteration and scheduling.")


def drift(work):
    # Recheck the original scheduling proof against a fresh projection of
    # a supported Go mutation. Rebuild its imports in a separate directory.
    bad = work / "changed"
    layout = "IterationLayout.lean"
    original = (work / layout).read_text()
    changed = (bad / layout).read_text()
    require(changed != original and changed == original.replace(
        "err.isNone && decide (txs > 0)", "err.isNone && decide (txs ≥ 0)"),
        "Expected the changed empty-block scheduling guard")
    for module in MODULES[:MODULES.index("IterationForward")]:
        compile_module(bad, module)
    name = "IterationForward.lean"
    shutil.copyfile(HERE / name, bad / name)
    log = reject(bad, name)
    require("error: unsolved goals" in log and "⊢ 0 < txs" in log and "⊢ ¬err = none" in log,
            "Expected failures of the eligibility and empty-block proofs.\n" + log)
    print("The schedule and empty-block proofs reject the changed Go guard.")


def main(work):
    for name in ("IterationLayout.lean", "IterationRows.lean"):
        path = work / name
        require(path.exists() and path.read_bytes() == (HERE / name).read_bytes(),
                f"Run project.py and review {name} before checking the iterator")
    seen = set()
    for name in MODULES:
        seen.update(compile_module(work, name))
    require(seen == REQUIRED, f"Changed kernel results {sorted(seen ^ REQUIRED)}")
    false_statements(work)
    drift(work)
    print(f"Checked {len(seen)} block iterator and sender scheduling results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
