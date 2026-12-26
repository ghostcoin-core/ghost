"""Check branch replacement after the fork and head publication proofs."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require, run, lean = (bridge[key] for key in ("require", "run", "LEAN"))
MODULES = (
    "ReorgTypes ReorgLayout ReorgWalk ReorgPrefix ReorgAnchor ReorgIndexes ReorgEffects "
    "ReorgContinuity ReorgCanonical ReorgCache ReorgBridge ReorgFixtures ReorgRows ReorgCases"
).split()
REQUIRED = {"Ghost.Reorganization." + name for name in (
    "lowerParts lowerFirst lowerMissing unequalLength unequalAt alignFound alignFirst alignIff "
    "noAnchor emptyOld exhaustedOld exhaustedNew cutShape cutEquation extendedIff walkIff "
    "cutError exhaustedLowerOld exhaustedLowerNew pathLength synchronized linkedTail "
    "linkedSuffix common distances pathNumbers newNumbers txIff differenceIff droppedOnly "
    "stableOrder seenAgain untilGap noWrap cleanupRange belowAnchor wrapFirst cleared "
    "replayAppend outside fresh lastMarker lastTransaction cleanedTx cleanedMarker finalMarker "
    "finalTx staysGone resurrected neverTouched tipRead fromWalk uniqueHeights markerBounds "
    "baseKept pastTip currentMarker beforeTip beforeTransaction beforeRead probeLength "
    "startDense probeStep aboveCut readUntil deleteExactly deriveSpan liveSuffix liveVacated "
    "priorPrefix archiveStable beyondGap stillLinked forkIff forkStops headCalls logCalls "
    "displaced compiled observed unchangedOnStop retainedOnStop purge firstLookup readTwice "
    "discarded atTip earlierWrite"
).split()}


def dependencies(work):
    # Use the objects checked earlier during this invocation, including
    # the transitive dependencies of ChoiceStore.
    runpy.run_path(str(HERE.parent / "forkchoice/check.py"))["dependencies"](work)
    for package, names in (
        ("publication", "PublicationEffects"),
        ("headpublication", "HeadSpec HeadLayout HeadBytes HeadMarkers HeadRead"),
        ("forkchoice", "ChoiceSpec ChoiceLayout ChoiceRule ChoiceChain ChoiceStore"),
    ):
        for name in names.split():
            source = work.parent / package / f"{name}.lean"
            expected = HERE.parent / package / source.name
            require(source.read_bytes() == expected.read_bytes(), f"Review the imported {name}")
            obj = source.with_suffix(".olean")
            shutil.copyfile(obj, work / obj.name)


def controls(work):
    base = """open Ghost.HeadPublication Ghost.Reorganization
def a : Block := ⟨⟨0,10⟩,[]⟩
def b : Block := ⟨⟨1,20⟩,[6,7]⟩
def c : Block := ⟨⟨1,30⟩,[7,8]⟩
def d : Block := ⟨⟨2,40⟩,[6,9]⟩
def p : Plan := ⟨a,[b],[d,c]⟩
"""
    for tag, claim in (
        ("Length", "walk [b,a] [a] = .ok ⟨a,[b],[]⟩"),
        ("Meet", "walk [b,a] [c,a] = .ok ⟨a,[b],[c]⟩"),
        ("Gap", "obsolete p [10,0,20] = [2]"),
    ):
        test = f"Observe{tag}.lean"
        changed = (work / f"Changed{tag}.lean").read_text()
        (work / test).write_text(changed + base + f"example : {claim} := by decide\n")
        bridge["must_reject"](work, test, f"changed {tag} projection")

    preamble = "import ReorgCache\n" + base + """
def emptyStore : Store := fun _ => []
def index : Block → Index := fun _ => .moved
def old := replay index emptyStore [a,b]
def switched := publish index old p [0] d
"""
    bridge["reject_examples"](work, preamble, [
        ("Current", "walk [] [c] = .stop .old", "skipping the missing current head"),
        ("Both", "walk [b] [c] = .stop .replacement", "reversing missing parent checks"),
        ("Longer", "walk [b,a] [d,c,a] = .ok ⟨a,[b],[c,d]⟩", "reversing the stored branch"),
        ("Shorter", "walk [b,a] [a] = .stop .replacement", "rejecting a rewind"),
        ("BeforeTip", "intermediate p = [c,d]", "publishing the candidate twice"),
        ("Order", "intermediate ⟨a,[],[d,c,b]⟩ = [c,b]", "reversing replay order"),
        ("Drop", "deletion p = []", "retaining an index solely for the candidate"),
        ("Shared", "deletion p = [6,7]", "deleting a transaction shared with an earlier block"),
        ("Repeat", "difference [1,2,1] [2] = [1]", "discarding duplicate deletion calls"),
        ("Cut", "cutoff ⟨a,[b],[c]⟩ = 1", "using the candidate as the cleanup boundary"),
        ("Holes", "obsolete p [1,0,1] = [2,4]", "skipping over a missing marker"),
        ("Wrap", "prune (2^64-1) [1,1,0] = [2^64-1,2^64]", "ignoring unsigned wrap"),
        ("Cache", "readBlockHash (cleaned index old p [0]) = 40", "promoting the tip early"),
        ("Return", "switched (.tx 6) = []", "losing a transaction restored by the candidate"),
        ("Stale", "canonical switched (fun _ => some []) 1 = 20", "reading the displaced block"),
        ("Archive", "canonical switched (fun _ => some [17]) 2 = 40", "ignoring archived data"),
        ("Early", "remaining (some ⟨20,1,0⟩) (.stop .old) = none", "purging after a missing parent"),
        ("StaleCache", "(fetch (some ⟨20,1,0⟩) (.ok p) none none).1 = .found ⟨20,1,0⟩",
         "using the old cached location after a switch"),
        ("Pending", "(fetch none (.ok p) none (some false)).1 = .missing", "hiding pending indexing"),
        ("NoRead", "canonical switched (fun _ => none) 2 = 40", "assuming the read callback ran"),
    ])


def main(work):
    dependencies(work)
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Review reorganization modules")
    seen = set()
    for module in MODULES:
        path = work / f"{module}.lean"
        if module not in ("ReorgLayout", "ReorgRows"):
            shutil.copyfile(HERE / path.name, path)
        require(path.read_bytes() == (HERE / path.name).read_bytes(), f"Review the projected {module}")
        out = run([*lean, "-o", f"{module}.olean", path.name], work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](out, module))
    require(seen == REQUIRED, f"Changed branch replacement results {sorted(seen ^ REQUIRED)}")
    controls(work)
    print(f"Checked {len(seen)} branch replacement results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
