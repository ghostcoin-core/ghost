"""Kernel checks and negative controls for the storage contract."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
REQUIRED = {"Ghost.Storage." + name for name in (
    "parentPredecessor parentWrap separateKinds exactBatch batchSize totalIncreases imageKeys "
    "distinctBatchKeys preimagePermutation readPriority signedPriority oldestFirst releasePrefix "
    "restoreFirst partitionQueue neverReleaseRecent keepOnlyRecent firstWindow matureOrder "
    "capIff capTarget noEarlyFlush postponed matureFlush unknownParent batchCritical stateFailure "
    "afterState pathFirst pathReturn archiveFailure archiveReturn cachedReturn successIff "
    "criticalIff batchAttempts exactAcks retainedPrefix batchAckIff stateAckIff archiveAckIff "
    "otherKeys installed retainedValue retainedTD diskCoverage batchDifferential initialHashNodes "
    "cleanReopen failureDifferential cacheDifferential"
).split()}


def main(work):
    seen = set()
    for name in ("StorageTypes", "StorageLayout", "Batch", "Retention", "BlockStorage",
                 "Readback", "StorageRows", "StorageCases"):
        path = work / f"{name}.lean"
        source = HERE / path.name
        if name not in {"StorageLayout", "StorageRows"}:
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"Review {name} against the node")
        result = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                               work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](result, name))
    require(seen == REQUIRED, f"Changed storage results {sorted(seen ^ REQUIRED)}")
    for name, claim in [
        ("Parent", "(writeBlockWithState {x with parentTD := none}).exit = .success"),
        ("Keys", "keyShape .header = keyShape .td"),
        ("Critical", "acknowledgments (writeBlockWithState {x with batchFailed := true}) = [.batch]"),
        ("State", "acknowledgments (writeBlockWithState {x with stateError := some 1}) = []"),
        ("Archive", "(writeBlockWithState {x with archiveError := some 2}).exit = .success"),
        ("Path", "mode true true = .archive"),
        ("Threshold", "cap {baseline with images := 4194304} ≠ []"),
        ("Elapsed", "flush {baseline with elapsed := 1, chosenRoot := some 5} 1 ≠ []"),
        ("Recent", "released (drain 1 [⟨1,1⟩, ⟨2,2⟩]) = [⟨1,1⟩, ⟨2,2⟩]"),
        ("Reopen", "diskRows.all (fun r => r.reopened) = true"),
    ]:
        test = f"Reject{name}.lean"
        (work / test).write_text(
            "import StorageCases\nopen Ghost.Storage\n"
            "def x := exampleInput .archive 1 5\n"
            f"example : {claim} := by decide\n")
        bridge["must_reject"](work, test, claim)
    print(f"Checked {len(seen)} storage results against the selected node.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
