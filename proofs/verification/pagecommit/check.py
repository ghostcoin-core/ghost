"""Replay the page commit proof with the checked storage and lease definitions."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
DEPENDENCIES = "PageTypes PageLayout PagePartition PageHistory PageNotes PageRead PageLease".split()
MODULES = (
    "CommitLayout CommitPlan CommitRead CommitLease CommitTrace CommitApply "
    "CommitTrials CommitRows CommitChecks"
).split()
REQUIRED = {"Ghost.PageCommit." + name for name in (
    "onlyTrees pageBoundary startExact slotExact fullPositions finalPage eligible countBound "
    "prefixFree firstPending pendingLimit pageLimit pendingFirst originalLookup continueAfterHit "
    "retryHere stopAtError emptyPrefix loadRefines pointOnly closedDB sameRead lookupBound "
    "scanBound acquiredBound appendReleased resumeBound releaseOrder releaseExactlyOnce "
    "boundedOperations storedProbe prefixTrace gapTrace failedTrace fallbackTrace suffixCount "
    "blockOnly densePage firstLookupFailure firstFailurePreserved bypass noRootAfterFailure "
    "sameBranch expectedRoot stageExact sameBlock stopBeforePublication samePublication "
    "coverage differential"
).split()}


def controls(work):
    preamble = (
        "import CommitChecks\nopen Ghost.SnapshotPages Ghost.PageCommit\n"
        "def empty : LeafSource := ⟨[],fun _ => .absent,fun _ => .exhausted⟩\n"
        "def noneHere : Pending := fun _ => none\n"
        "def headHit : Pending := fun i => if i = 2 then some ⟨[9],[],none⟩ else none\n"
    )
    bridge["reject_examples"](work, preamble, [
        ("CommitMarker", "validTree 2 = true", "closing a page for a marker list"),
        ("CommitPartial", "closes true 4094 = true", "closing a partial page"),
        ("CommitPage", "pageNumber 4095 = 1", "writing the next page"),
        ("CommitPending", "scanCount headHit [0,1,2,3] = 3", "skipping a pending slot"),
        ("CommitShort", "startScan 7 true = true", "scanning only seven positions"),
        ("CommitWrapped", "startScan 4095 false = true", "scanning a wrapped store"),
        ("CommitPriority", "(lookupLoop empty headHit [2]).actions = [.point 2]",
         "reading a pending position from disk"),
        ("CommitGap", "(resume empty noneHere [4] (load empty [4])).actions = "
         "[.advance 4,.point 4,.release]", "a point read before release"),
        ("CommitClosed", "(readPage empty noneHere true (some 2) (List.range 8)).actions = [.release]",
         "releasing an unacquired iterator"),
        ("CommitFailed", "(load ⟨[],fun _ => .absent,fun _ => .failed 5⟩ [0,1]).actions = "
         "[.advance 0,.release,.point 0]", "retrying an I/O error"),
        ("CommitCopies", "(runTrial ⟨7,2,[7,8],.clean,7,⟨0,[],.success,[]⟩⟩).leaves = [1,2]",
         "overwriting incoming leaves"),
    ])
    layout = (work / "CommitLayout.lean").read_text()
    for name, old, new, claim in [
        ("Count", "if (p i).isSome", "if (p i).isNone", "scanCount (fun _ => none) [1,2] = 2"),
        ("Threshold", "n < threshold", "n ≤ threshold", "startScan 8 true = true"),
        ("Guard", "(last+1) % pageSize", "last % pageSize", "closes true 4095 = true"),
        ("Wrap", "+ modulus - pageSize", "- pageSize", "pageStart 4294967295 = 4294963200"),
        ("Retry", "retry (i : Nat) := i", "retry (i : Nat) := i+1", "retry 7 = 7"),
    ]:
        require(layout.count(old) == 1, f"Expected projected expression {old}")
        filename = f"ChangedCommit{name}.lean"
        (work / filename).write_text(layout.replace(old, new) +
                                     f"\nopen Ghost.PageCommit\nexample : {claim} := by decide\n")
        bridge["must_reject"](work, filename, f"changing {old} to {new}")


def main(work):
    sibling = work.parent / "snapshotpages"
    for name in DEPENDENCIES:
        src, obj = sibling / f"{name}.lean", sibling / f"{name}.olean"
        require(src.is_file() and obj.is_file() and
                src.read_bytes() == (HERE.parent / "snapshotpages" / src.name).read_bytes(),
                f"Recheck snapshotpages before pagecommit, dependency {name} missing or changed")
        shutil.copyfile(obj, work / obj.name)
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        if name not in {"CommitLayout", "CommitRows"}:
            shutil.copyfile(HERE / path.name, path)
        require(path.is_file() and path.read_bytes() == (HERE / path.name).read_bytes(),
                f"Rerun project.py and review {name}")
        output = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                               work, LEAN_PATH=str(work))
        proven = bridge["check_axioms"](output, name)
        require(not seen.intersection(proven), f"Duplicate theorem in {name}")
        seen.update(proven)
    require(seen == REQUIRED, f"Changed page commit results {sorted(seen ^ REQUIRED)}")
    controls(work)
    print(f"Checked {len(seen)} history page commit results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
