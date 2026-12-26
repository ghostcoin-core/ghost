"""Check the page model, compiled observations and failure controls in Lean."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
REQUIRED = {"Ghost.SnapshotPages." + name for name in (
    "progress stepShape allLegal legalCalls planRange orderedCover readsOnce pageIndexFits "
    "replyFields oldCovers oldBound savedPages previousInRange completeReplies batchAccepted "
    "historyFailure shapeFirst firstFailure retainedSlot finalSlot samePages readsInRange "
    "pageEmpty fullPage finalPartial bufferSize recordFits consumedPrefix allPositions "
    "storedWidths storedRoundTrip packedWidth packedLeaf noteTag tagWidth noSlabOverlap "
    "noteAllocation historyFirst mismatch rejectCount checkedIff hintInputs hintOrder "
    "abortHints sameTables splitOverflow hintPosition concatPath sameRecord sameWitnesses "
    "witnessCount pathWidth sharedTailWidth recordWidth sharedWidth pageAllocation sameSuffix "
    "stableHistory stablePrevious shiftFits sameRows snapshotEquivalent planCoverage "
    "planDifferential boundarySaving replyDifferential replyBatchDifferential noteDifferential "
    "pathDifferential recordCoverage spillOffset spillDifferential"
).split()}


def main(work):
    seen = set()
    for name in ("PageTypes", "PageLayout", "PagePartition", "PageHistory", "PageReplies",
                 "PageNotes",
                 "PageHints", "PageWitness", "PageEquivalence", "PageRows", "PageCases"):
        path = work / f"{name}.lean"
        source = HERE / path.name
        if name not in {"PageLayout", "PageRows"}:
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"Review {name} against the node")
        result = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                               work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](result, name))
    require(seen == REQUIRED, f"Changed snapshot page results {sorted(seen ^ REQUIRED)}")

    for name, claim in [
        ("Small", "(calls 1).map Request.method = [.single]"),
        ("Tail", "(calls 9).map Request.size = [8, 8]"),
        ("Overlap", "(oldVisits 9).length = (visits 9).length"),
        ("Filled", "occupied 1 4097 = pageLeaves"),
        ("Outside", "occupied 1 4096 = 1"),
        ("WrongTree", "pageOK 1 4 8 0 ⟨8,1,5,1,1⟩ = true"),
        ("ShortSet", "checkBatch 1 4 ⟨.pageSet,0,8⟩ (some [⟨9,1,4,1,1⟩]) = some (.entry 0)"),
        ("FirstBad", "firstBad 1 4 0 0 [⟨0,1,4,1,1⟩, ⟨3,1,4,1,1⟩] = some 0"),
        ("Storage", "(storedValue (List.replicate 421 0)).isSome = true"),
        ("Tag", "copiedTag (packed (sampleNote [1,2,3] true)) = [1,2,4]"),
        ("Root", "accepted (checkedHints ⟨0,0,4,some 5,[]⟩) = true"),
        ("Missing", "accepted (checkedHints ⟨0,0,0,none,[]⟩) = true"),
        ("Leaf", "witnessSize true = witnessSize false"),
        ("Sibling", "pathBytes 2 3 (fun _ i => [i.toUInt8]) [] = [3,3]"),
        ("Spill", "spillPlan 0 [17, 16] = [(17,16,0), (16,16,0)]"),
    ]:
        test = f"RejectPage{name}.lean"
        (work / test).write_text(
            "import PageCases\nopen Ghost.SnapshotPages\n"
            "def accepted : Except HintError HintInput → Bool\n"
            "  | .ok _ => true\n  | .error _ => false\n"
            f"example : {claim} := by decide\n")
        bridge["must_reject"](work, test, claim)
    print(f"Checked {len(seen)} results for restore snapshot pages.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
