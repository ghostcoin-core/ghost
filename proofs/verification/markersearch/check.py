"""Check marker search and its link to batch publication after history."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
HISTORY = "SyncRules Fork HistoryReplay Walk Revert Movement Publish".split()
QUOTA = "BudgetRows BoundedRead SnapshotCount".split()
QUOTA_REQUIRED = {"Ghost.Quota." + name for name in (
    "production midpoint halves wordSafety finished alwaysBounded searchCorrect counts readBound "
    "readErrorStops firstFailure noScan"
).split()}
MODULES = (
    "MarkerLayout MarkerPath MarkerRead MarkerFault MarkerIndex MarkerWrites MarkerCommit "
    "MarkerKinds MarkerCost MarkerTrials MarkerRows MarkerChecks"
).split()
REQUIRED = {"Ghost.MarkerSearch." + name for name in (
    "samePivot pivotWidth resultBounds initial offPath pathStep "
    "skippedKnown filterCons searchStep walkExact noHint probeOrder exactSearch "
    "lastIndex freshAttempt failureLast unobservedFault exactFailure bounded countPrefix "
    "nextMonotone nextWithin finalPosition originalIndexes noPastEnd foundCount sameNextFree slotFits "
    "foldCons keepIndex rolledPast sameAddress stagedSpan typedWrites writeView committed "
    "coldReady lookupSame replaySame emptyRange interrupted "
    "kindRange allPositions fullPosition otherKind emptyHints commitKind "
    "splitAnswer searchSpan pathCost advance appendSeries amortized seriesBound productionBound "
    "trialCoverage readsDifferential"
).split()}


def controls(work):
    preamble = (
        "import MarkerChecks\nopen Ghost.MarkerSearch Ghost.Quota\n"
        "def gap : Reader := fun i => if i < 4 then .stored 0 else .missing\n"
        "def bad : Reader := fun i => if i = 3 then .failed else gap i\n"
        "def h : Hint := ⟨0,0,3⟩\n"
    )
    bridge["reject_examples"](work, preamble, [
        ("Holes", "(markerCount 0 h gap 4 8).logical.count = some 3",
         "using only the end of the writes despite an old entry after a gap"),
        ("FreshProbe", "(markerCount 0 h gap 4 8).physical = []", "skipping a new address"),
        ("FailureStop", "(markerCount 0 h bad 4 8).logical.count = some 4",
         "ignoring a newly reachable read error"),
        ("FailedAddress", "(markerCount 0 h bad 4 8).physical = [3,4]",
         "reading again after the first failure"),
        ("OtherList", "(markerCount 1 h gap 4 8).physical = [3]", "using a different index"),
        ("LastList", "(markerCount maxHeight ⟨maxHeight,0,3⟩ gap 4 8).physical = [3]",
         "reusing a terminal index after a possible wrap"),
        ("FreshRetry", "(markerCount 0 cold gap 4 8).physical = [3]",
         "retaining a speculative hint on retry"),
        ("WordEnd", "(stage (start 0 maxPosition) 0 maxPosition).after = 0",
         "wrapping the exclusive end at uint32"),
        ("Rollover", "placements 8 ⟨0,7⟩ 2 = [⟨0,7⟩,⟨0,0⟩]", "ignoring list rollover"),
        ("Exhausted", "firstFree (fun _ => returned 8) 8 1 maxHeight = .pending",
         "advancing past the last index"),
        ("ColdCharge", "(markerCount 0 cold (fun _ => .missing) 4 8).physical.length ≤ 3",
         "omitting the cold search cost"),
        ("IndividualCost", "(markerCount 0 ⟨0,4,5⟩ (fun i => if i < 5 then .stored 0 else .missing) "
         "4 8).physical.length ≤ 1", "bounding every individual update by one read"),
        ("SeparateKinds", "setKind (fun _ => cold) 2 h 3 = h", "sharing a hint between marker kinds"),
    ])
    layout = (work / "MarkerLayout.lean").read_text()
    for name, old, new, claim in [
        ("Path", "h.first ≤ hi", "h.first < hi", "previous ⟨0,4,6⟩ 1 4 = true"),
        ("Write", "∧ mid < h.after", "∧ mid ≤ h.after", "written ⟨0,0,3⟩ 3 = false"),
        ("Probe", "!previous h lo hi &&", "!previous h lo hi ||",
         "needsProbe ⟨0,0,3⟩ 0 8 4 = false"),
        ("After", "after := position+1", "after := position", "(stage cold 0 1).after = 2"),
        ("Tag", "kind = 2 ∨ kind = 3", "kind = 2 ∨ kind = 1", "recordMarker 3 = true"),
    ]:
        require(layout.count(old) == 1, f"Review the projected guard {old}")
        test = f"ChangedMarker{name}.lean"
        (work / test).write_text(layout.replace(old, new) +
                                 f"\nopen Ghost.MarkerSearch\nexample : {claim} := by decide\n")
        bridge["must_reject"](work, test, f"changing {old} to {new}")


def check(work, source, modules):
    seen = set()
    for name in modules:
        path = work / f"{name}.lean"
        if name not in {"MarkerLayout", "MarkerRows"}:
            shutil.copyfile(source / path.name, path)
        require(path.is_file() and path.read_bytes() == (source / path.name).read_bytes(),
                f"Rerun project.py and review {name}")
        output = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                               work, LEAN_PATH=str(work))
        proven = bridge["check_axioms"](output, name)
        require(not seen.intersection(proven), f"Duplicate theorem in {name}")
        seen.update(proven)
    return seen


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected marker modules")
    sibling = work.parent / "history"
    for name in HISTORY:
        source = HERE.parent / ("quota" if name == "HistoryReplay" else "history")
        src, obj = sibling / f"{name}.lean", sibling / f"{name}.olean"
        require(src.is_file() and obj.is_file() and src.read_bytes() == (source / src.name).read_bytes(),
                f"Recheck history before markersearch, dependency {name} missing or changed")
        shutil.copyfile(obj, work / obj.name)
    quota = check(work, HERE.parent / "quota", QUOTA)
    require(quota == QUOTA_REQUIRED, f"Changed count dependencies {sorted(quota ^ QUOTA_REQUIRED)}")
    seen = check(work, HERE, MODULES)
    require(seen == REQUIRED, f"Changed marker results {sorted(seen ^ REQUIRED)}")
    controls(work)
    print(f"Checked {len(seen)} marker results and {len(quota)} count dependencies.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
