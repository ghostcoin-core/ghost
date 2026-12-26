"""Replay the stream proofs, recorded examples and changed-source controls."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
projection = runpy.run_path(str(HERE / "project.py"))
require = bridge["require"]
CHANGES = projection["CHANGES"]
FALSE_CLAIMS = projection["controls"]["FALSE_CLAIMS"]
PRELUDE = "\nopen Ghost.StreamPaths\n"
MODULES = (
    "EdgeShared ExtractedStream SiblingJoin SiblingPush SiblingFold Retained ResumeMarks "
    "CoinStream ResumeReplay StreamLimit LoopSource StreamCases ObservedStream"
).split()
REQUIRED = {"Ghost.StreamPaths." + name for name in (
    "joinRanges writeElsewhere updateBelow adjacentBefore oldMarks oldPartial newMark noEarlier "
    "ready filled writeOdd writeEven carryHash carryLength carryRange storeBound cutsOrdered shiftOdd "
    "carrySafe carryMarks carryPartial climbHash finishHash finishSpec climbRange climbSafe climbPath "
    "finishPath siblingAt finishedRoot keptOrder rankOf initially clearValid addOrder beforeCarry "
    "planSafe addValid prefixCorrect rootRead freezeCuts freezeRead freezeEntry freezeResult widthTest "
    "sourceBit nextStart widthSafe scanExact offsetExact offsetBound marksOfOccupied resumeMarks "
    "sameOk resumeDecision pushDecision resumeAccept resumeRefusal resumeSuccess resumeValid pushAccept "
    "pushRefusal pushSuccess pushValid pushSelect singletonOf takeExact resumeSaved lockStep runSame "
    "sameObservation fromEmpty transfer resumeReplay carryStops slotRange fullRead fullRefusal "
    "finalMarker lastPush pushProjection foldProjection finishProjection"
).split()}
IMPORTED = {"Ghost.Opening.Frontier." + name for name in (
    "start restrict mergePatch modelStep compress complete padding partialRoot readRoot extended "
    "pushLoopMatches rootLoopMatches atMostDepth exitsFull"
).split()}
GENERATED = {"Ghost.StreamPaths.native" + name for name in (
    "Join Snapshot0 Snapshot1 Snapshot5 Snapshot7 Snapshot8 Snapshot13 ResumeBusy ResumeOutside "
    "ResumeEmpty ResumeRoot ResumePass PushEmpty PushDuplicate PushGap PushPass Scan1at0 Scan5at3 "
    "Scan5at4 Scan13at7 Scan13at8 Scan13at12 Scan32at31 Scan129at17 LastPath PushFull ScanFull ScanBefore"
).split()}


def controls(work, bad):
    base = "import ExtractedStream\n" + PRELUDE
    base += "".join(f"example : {claim} := by decide\n" for *_, claim in CHANGES)
    (bad / "Baseline.lean").write_text(base)
    bridge["run"]([*bridge["LEAN"], "Baseline.lean"], bad, LEAN_PATH=str(bad))
    for name, *_, claim in CHANGES:
        variant = (work / name / "ExtractedStream.lean").read_text()
        if name in projection["controls"]["COMPILED"]:
            sample = (work / name / "join.txt").read_text()
            observed = f"Observed{name}.lean"
            (bad / observed).write_text(
                variant + "\nnamespace Ghost.StreamPaths\n" + sample + "\nend Ghost.StreamPaths\n")
            log = bridge["run"]([*bridge["LEAN"], observed], bad, LEAN_PATH=str(bad))
            require(bridge["check_axioms"](log, name) == {"Ghost.StreamPaths.nativeJoin"},
                    f"Missing altered {name} comparison")
        test = f"Altered{name}.lean"
        (bad / test).write_text(variant + PRELUDE + f"example : {claim} := by decide\n")
        bridge["must_reject"](bad, test, f"the altered {name} rule")
    bridge["reject_examples"](bad, "import ObservedStream\n" + PRELUDE, FALSE_CLAIMS)


def main(work):
    parts = projection["checked_source"]()
    for name, text in parts.items():
        require((work / name).read_text() == text, f"Changed stream input {name}")
    for local, staged in (("driver.rs", "main.rs"), ("extract.rs", "parser/src/main.rs")):
        require((work / staged).read_bytes() == (HERE / local).read_bytes(), f"Changed {local}")
    projection["variants"](work, parts)
    bad = work / "negative"
    bad.mkdir()
    seen = set()
    for module in MODULES:
        source, obj = module + ".lean", module + ".olean"
        if source not in parts and source not in projection["PINS"]:
            shutil.copyfile(HERE / source, work / source)
        log = bridge["run"]([*bridge["LEAN"], "-o", obj, source], work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](log, module))
        shutil.copyfile(work / obj, bad / obj)
    expected = REQUIRED | GENERATED | IMPORTED
    require(seen == expected, f"Changed stream results {sorted(seen ^ expected)}")
    controls(work, bad)
    print(f"Checked {len(REQUIRED)} local stream proofs, {len(IMPORTED)} shared frontier results, "
          f"{len(GENERATED)} recorded comparisons, {len(CHANGES)} rule changes, "
          f"{len(projection['controls']['COMPILED'])} recompiled changes and "
          f"{len(FALSE_CLAIMS)} false claims.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check.py WORK")
    main(Path(sys.argv[1]).resolve())
