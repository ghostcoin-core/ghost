"""Check the snapshot proofs and the exact compiled-node observations."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
MODULES = (
    "JournalState Snapshot UndoProofs RevisionSearch RollbackTrace Observables Observed Differential"
).split()
GENERATED = {"Snapshot", "Observed"}
REQUIRED = {"Ghost.Rollback." + name for name in (
    "readPut putBack putOld cancelRecord undoEdit editLength replayPrefix rewindSuffix rewindEdit rewindHere "
    "rewindBatch restoreBatch bisectRange bisectBoundary searchBoundary searchLive "
    "revertLive revertMissing clearInvalidates retainDirty retainDirtyBatch "
    "explicitDirtySurvives validStart validEdit markPrior validMark validSave "
    "restoreCopy refineStep refineTrace snapshotIsolation stateDBRows fundingRows fundingConservation"
).split()}


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected rollback modules")
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        source = HERE / path.name
        if name not in GENERATED:
            shutil.copyfile(source, path)
        require(path.is_file() and path.read_bytes() == source.read_bytes(),
                f"Missing or changed rollback input: {path.name}")
        output = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                               work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, name))
    require(REQUIRED == seen, f"Changed rollback results: {sorted(REQUIRED ^ seen)}")
    negative = work / "negative"
    negative.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, negative / obj.name)
    for name, claim in (
        ("reuse", "(snapshot (snapshot {}).2).1 = 0"),
        ("stale", "(revert (snapshot {}).2 1).isSome = true"),
        ("nested", "((revert (snapshot (snapshot {}).2).2 0).getD {}).validRevisions.length = 1"),
        ("missingUndo", "(rewind (applyEdit {} (.refund 8)) 0).ledger.view.refund = 8"),
        ("retainedLog", "(rewind (applyEdit {} (.log 1 5)) 0).ledger.view.logSize = 1"),
        ("zeroDirty", "(rewind (mark (applyEdit {} (.touch 3)) 3) 0).ledger.dirties 3 = 0"),
        ("cleared", "(revert (clear (snapshot {}).2) 0).isSome = true"),
    ):
        test = f"{name}.lean"
        (negative / test).write_text(
            f"import Differential\nopen Ghost.Rollback\nexample : {claim} := by decide\n")
        bridge["must_reject"](negative, test, claim)
    print(f"Checked {len(seen)} snapshot and rollback results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
