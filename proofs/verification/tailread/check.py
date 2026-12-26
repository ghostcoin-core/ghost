"""Replay the ordered restore proofs against checked history and page modules."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
DEPENDENCIES = {
    ("snapshotpages", "snapshotpages"): (
        "PageTypes PageLayout PagePartition PageHistory PageNotes PageRead PageLease"
    ),
    ("historyframe", "range"): "RangeTags NodeFormat",
    ("historyframe", "historyframe"): (
        "HistoryFrameLayout HistorySlots HistoryFrameWrite HistoryCoverage"
    ),
}
MODULES = (
    "TailLayout TailRuns TailRead TailLease TailStep TailGroup TailBlock TailPublish TailTrials "
    "TailRows TailChecks"
).split()
REQUIRED = {"Ghost.TailRead." + name for name in (
    "constants pageAligned route extraBound runBound seriesLength extraPrefix runPrefix splitRun shorter "
    "firstGap maximalRun alignedEnd exactPosition samePage noEarlyBoundary storedEntry "
    "sameFields pointLoop sameLoop shortRun sameRead refused fallback scanFailure failedEntry "
    "balancedLoop orderedRelease onePhysicalRelease denseActions loopBound boundedRun firstFailure prepared "
    "noTreeRollover noIndexWrap markerRollover pageMismatch noStoredPage notBoundary "
    "nextPrepared collapsedMarkers exactCount singleMarkerStep replayStep replaySeries sameGroup "
    "restoreUpdate lastUpdate unchangedKind splitSingle uniform oneKind splitOriginal stableDrop "
    "sameBlock wrappedBlock directChild lastIndex nextIndex omittedFirst rootRequired atomicFinish "
    "atomicFailure published samePublication fromFrame choicesCoverage runsDifferential "
    "trialCoverage readsDifferential"
).split()}


def controls(work):
    preamble = (
        "import TailChecks\nopen Ghost.TailRead Ghost.SnapshotPages Ghost.HistoryFrame\n"
        "def noRows : LeafSource := ⟨[],fun _ => .absent,fun _ => .exhausted⟩\n"
        "def s : Slot := ⟨1,0,7⟩\n"
        "def item : Entry := ⟨0,6,[],[]⟩\n"
        "def full : View := ⟨0,4096,[7],[item]⟩\n"
    )
    bridge["reject_examples"](work, preamble, [
        ("EmptyRun", "runSize s [] = 0", "a run without its first slot"),
        ("SkipPosition", "runSize s [⟨1,0,9⟩] = 2", "crossing a position gap"),
        ("MixKinds", "runSize s [⟨0,0,8⟩] = 2", "crossing into a different kind"),
        ("ChangeTree", "runSize s [⟨1,1,8⟩] = 2", "crossing into a different index"),
        ("NextPage", "runSize ⟨0,0,4095⟩ [⟨0,0,4096⟩] = 2", "reading past a page check"),
        ("LastPosition", "runSize ⟨0,0,4294967295⟩ [⟨0,0,0⟩] = 2", "wrapping a position"),
        ("Unsupported", "useScan 4096 false = true", "opening on a wrapped store"),
        ("Acquisition", "(readRun noRows 3 true (some 2) (series s 0 8)).actions = [.release]",
         "releasing a refused reader"),
        ("RetryGap", "(readLoop noRows 3 true [s]).actions = [.advance 7,.point 7,.release]",
         "retry before release"),
        ("NextError", "(readLoop ⟨[],fun _ => .absent,fun _ => .failed 3⟩ 3 true [s]).actions = "
         "[.advance 7,.release,.point 7]", "retrying a failed iterator"),
        ("Missing", "(readLoop noRows 3 false [s,s]).actions = [.point 7,.point 7]",
         "reading after a missing entry"),
        ("TreeRollover", "prepare 4096 ⟨1,1,0⟩ full = .ok ⟨1,0,[],[item]⟩",
         "same-block tree rollover"),
        ("MarkerRollover", "prepare 4096 ⟨2,1,0⟩ full = .ok ⟨1,0,[],[]⟩",
         "dropping earlier marker entries"),
        ("WrappedTree", "beyond 4096 1 { full with index := lastTree } = some ⟨1,0,0⟩",
         "wrapping a final tree index"),
        ("PrimaryError", "(runTrial ⟨0,8,.height,0,⟨[],.success,[]⟩⟩).status = .success",
         "accepting a slot from the wrong block"),
    ])
    source = (work / "TailLayout.lean").read_text()
    for name, old, new, claim in [
        ("Condition", "j < limit", "j ≤ limit", "runSize ⟨1,0,4095⟩ [⟨1,0,4096⟩] = 1"),
        ("Threshold", "count ≥ threshold", "count > threshold", "useScan 8 true = true"),
        ("Marker", "k = 2 ∨ k = 3", "k = 2 ∨ k = 0", "marker 3 = true"),
        ("EqualHeight", "actual ≠ want", "actual > want", "otherHeight 6 7 = true"),
        ("Position", "first.position+j", "first.position+j+1", "runSize ⟨0,0,0⟩ [⟨0,0,1⟩] = 2"),
        ("Root", "count % pageWidth", "(count+1) % pageWidth", "checksPage 4096 = true"),
        ("Tag", "tagWidth : Nat := 3", "tagWidth : Nat := 4",
         "(entry ⟨0,0,0⟩ ⟨[],[1,2,3,4],none⟩).tag = [1,2,3]"),
    ]:
        require(source.count(old) == 1, f"Review the guard {old}")
        test = f"ChangedTail{name}.lean"
        (work / test).write_text(source.replace(old, new) +
                                 f"\nopen Ghost.TailRead\nexample : {claim} := by decide\n")
        bridge["must_reject"](work, test, f"changing {old} to {new}")


def main(work):
    for (checked, original), names in DEPENDENCIES.items():
        sibling = work.parent / checked
        for name in names.split():
            src, obj = sibling / f"{name}.lean", sibling / f"{name}.olean"
            require(src.is_file() and obj.is_file() and
                    src.read_bytes() == (HERE.parent / original / src.name).read_bytes(),
                    f"Recheck {checked} before tailread, dependency {name} missing or changed")
            shutil.copyfile(obj, work / obj.name)
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        if name not in {"TailLayout", "TailRows"}:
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
    print(f"Checked {len(seen)} ordered restore results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
