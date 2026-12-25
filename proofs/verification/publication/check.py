"""Kernel checks for publication order, outcomes and message payloads."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
REQUIRED = {"Ghost.Publication." + name for name in (
    "batchContents blockContents logsInOrder droppedOrder noReplaySide validBatch validBlock "
    "noEmptyBatches statusCodes writeFailure selectionFailure reorgFailure canonicalOrder "
    "sideOrder failedOrder failedQuiet canonicalIff sideIff successIff stopped lockedOrder "
    "publicCanonicalIff publicSideIff publicSuccessIff threshold replayOrder displacedOrder "
    "reorganizedLogs sendEffects messagesAppend writesAppend evictionsAppend switchEffects "
    "canonicalSends canonicalWrites sideEffects publicEffects evictionRule noPublicationOnError "
    "reorgCalledIff reorgFeedAbsent canonicalFeedOnly finalWrite allCalls resultsAgree sendsAgree"
).split()}


def main(work):
    seen = set()
    for name in ("PublicationTypes", "ReorgEvents", "PublicationLayout", "Publication",
                 "PublicationEffects", "PublicationRows", "PublicationCases"):
        path = work / f"{name}.lean"
        source = HERE / path.name
        if name not in {"PublicationLayout", "PublicationRows"}:
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"Review {name} against the node")
        result = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                               work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](result, name))
    require(seen == REQUIRED, f"Changed publication results {sorted(seen ^ REQUIRED)}")
    for name, claim in [
        ("Closed", "(WriteBlockAndSetHead false x).status = .canonical"),
        ("Write", "(writeBlockAndSetHead {x with writeError := some 1, choiceError := some 2}).error "
                  "= some (.choice 2)"),
        ("Direct", "(writeBlockAndSetHead x).error = some (.reorg 3)"),
        ("Fork", "(writeBlockAndSetHead {x with parent := 100}).status = .canonical"),
        ("Side", "messages (writeBlockAndSetHead {x with selected := false}).actions = [.head 7]"),
        ("Evict", "evictions (writeBlockAndSetHead {x with choiceError := some 2}).actions = [107]"),
        ("Order", "messages (writeBlockAndSetHead x).actions = "
                  "[.chain 7 107 [8], .head 7, .logs [8]]"),
        ("Batch", "notify 2 .dropped [] [⟨1, [3,4]⟩, ⟨2, [5]⟩] = "
                  "[.side 1, .removed [3,4], .side 2, .removed [5]]"),
    ]:
        test = f"Reject{name}.lean"
        (work / test).write_text(
            "import PublicationEffects\nopen Ghost.Publication\n"
            "def x : Input := ⟨7, 107, 106, 106, [8], true, none, none, true, some 3, [], []⟩\n"
            f"example : {claim} := by decide\n")
        bridge["must_reject"](work, test, claim)
    print(f"Checked {len(seen)} publication results against the selected node.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
