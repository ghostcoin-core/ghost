"""Kernel checks for the native restore planner, source correspondence and replay."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
projection = runpy.run_path(str(HERE / "project.py"))
require = bridge["require"]

MODULES = (
    "PlanTypes ExtractedPlan PlanSearch PlanBounds PlanCoverage PlanSelect PlanSend PlanRead "
    "ExtractedFollow PlanSchedule PlanWalk PlanResult PlanOrigin PlanReplay ObservedPlan PlanExamples"
).split()

REQUIRED = {"Ghost.RestorePlan." + name for name in (
    "noWrap halfWindow doubleWindow foundBound halfComplete doubleComplete complete highest outside "
    "publicPlan checkedCounts sessionReplay walkReplay routes firstMissing selectedInSession "
    "verifiedOrigin readExact candidateExact checkedExact markerExactInputs codeExact intendedSend "
    "indices leafAddress absentPredecessor skippedPrefix exhausted acceptedLast totalQueries "
    "queryBudget defaultBudget planExact schedule fullLength slots matchesPlan followLinked "
    "allReplies paired followOnly notePair firstProbe overflow beyondPads prepend midpoint halfWidth "
    "halfSafe doublingStep doubleSafe searchSafe spareProbe selectedProbe winnerAssoc leftFold "
    "chooseNone chooseBest selectLowest selectMiss predecessorBest markerHit markerBefore bucketBound "
    "productFits emptyBucket paddingBound tagBound markBound linked requested probeShape probeLength "
    "probeLinked activeOrPad selectedReply candidateVerdict fresh uniqueSkips walkBound walkOrder "
    "sessionCount sessionAt"
).split()}

PRELUDE = """
open Ghost.RestorePlan

def testSource : Observations where
  tag := fun _ => 1
  lookupBuckets := 7
  markerBuckets := 4
  overflowBuckets := 5
  random := id
  count := fun _ => 100
  draw := fun _ => 3
  fetch := fun _ => .hints [⟨0,0,8192⟩]
  openNote := fun _ _ => .other
  unpad := fun _ => none
  openShort := fun _ _ => none
  marker := fun _ => 0
  commitment := Contents.token
"""

ORIGINAL = {
    "Last": "doubleTest 1024",
    "Half": "halfTest 2 4",
    "Skip": "tagEligible 7 [(7,3)] ⟨7,3,1⟩ = false",
    "Note": "subject 5 ⟨true,4,0⟩ = false",
    "Count": "sessionLimit 0 = 1",
    "Route": "database .overflow = .hintOverflow",
    "Page": "((follow testSource (.found 0 4096))[2]?.map (fun e => e.request.record)) = some 1",
    "Index": "((follow testSource .nothing)[7]?.map (fun e => e.request.record)) = some 2",
}

FALSE_CLAIMS = (
    ("Early", "(search (fun _ _ => none)).steps.length = 0", "skipping the first probe"),
    ("NoPad", "(search (fun _ n => if n < 1024 then some n else none)).steps.length = 22",
     "consuming the last padding slot"),
    ("End", "(search (fun _ n => if n < 1024 then some n else none)).outcome = .beyond",
     "excluding number 1023"),
    ("Beyond", "(search (fun _ n => some n)).outcome = .found 1024 1024", "returning the boundary probe"),
    ("Gap", "(search (fun _ n => if n = 1 then none else some n)).outcome = .found 2 2",
     "assuming completeness with gaps"),
    ("Earlier", "select (.hints [⟨5,9,0⟩,⟨5,7,1⟩]) 5 [] = some ⟨5,9,0⟩", "taking the first unordered hint"),
    ("Tie", "select (.hints [⟨5,7,0⟩,⟨5,7,1⟩]) 5 [] = some ⟨5,7,1⟩", "taking the last equal minimum"),
    ("OtherTag", "select (.hints [⟨5,7,0⟩]) 5 [(9,7)] = none", "skipping an unrelated tag"),
    ("Lower", "predecessor (.hints [⟨5,7,0⟩,⟨5,8,1⟩]) 6 = some ⟨5,7,0⟩", "taking the first equal maximum"),
    ("Marker", "markerChoice (.markers [⟨5,1⟩,⟨6,2⟩,⟨6,3⟩]) 6 = some ⟨5,1⟩",
     "preferring a predecessor over an exact marker"),
    ("Bucket", "bucket (2^64-1) 64 = 64", "rounding the final bucket past the end"),
    ("Empty", "paddingRecord 0 9 = 9", "using a draw for an empty database"),
    ("Pages", "leafIndex 4095 = 4095", "using a page offset as a minipage offset"),
    ("Reply", "(send testSource 2 .probe (some 8)).answer = .record 0", "substituting a reply"),
    ("Real", "(send testSource 2 .probe (some 0)).padding = true", "confusing record zero with padding"),
    ("Overflow", "(intended ((follow testSource .beyond)[8])) = none", "padding the overflow query"),
    ("IndexWhenFound", "absentLow testSource (.found 0 3) = some 8192",
     "using the low lookup hint after a hit"),
    ("WrongNumber", "subject 4 ⟨true,3,0⟩ = true", "accepting another note number"),
    ("Short", "candidate (fixture ⟨1,0,0,0,0⟩) 0 0 (.note 379 0) (.leaves [0]) = some (⟨true,0,0⟩,0)",
     "using a short note"),
    ("Silent", "(restore (fun _ => testSource) 0).sessions.length = 0", "running no session for a zero limit"),
    ("Continue", "(restore (fun _ => testSource) 16).sessions.length = 16",
     "retrying after an absent first tag"),
    ("Unchecked", "(restore (fun _ => fixture ⟨1,4096,1,0,0⟩) 1).verified.isSome = true",
     "reporting a failed commitment check as verified"),
    ("Duplicate", "(restore (fun _ => fixture ⟨1,4096,1,0,0⟩) 2).skipped.length = 2",
     "retrying the same candidate"),
)


def controls(work, bad, units, observations):
    baseline = "import ExtractedFollow\n" + PRELUDE
    baseline += "".join(f"example : {p} := by decide\n" for p in ORIGINAL.values())
    (bad / "Baseline.lean").write_text(baseline)
    bridge["run"]([*bridge["LEAN"], "Baseline.lean"], bad, LEAN_PATH=str(bad))
    require(set(ORIGINAL) == {c[0] for c in projection["CHANGES"]}, "Missing source control")
    for label, _, _, before, after in projection["CHANGES"]:
        other = projection["read_units"](work / label)
        require(other == projection["changed"](units, before, after), f"Changed {label} projection")
        require((work / label / "ObservedPlan.lean").read_text() != observations, f"No change for {label}")
        changed, = (text for name, text in other.items() if text != units[name])
        name = f"Altered{label}.lean"
        (bad / name).write_text(changed + PRELUDE + f"example : {ORIGINAL[label]} := by decide\n")
        bridge["must_reject"](bad, name, f"the altered Rust {label} decision")
    bridge["reject_examples"](bad, "import PlanExamples\n" + PRELUDE, FALSE_CLAIMS)


def main(work):
    parts = projection["source"]()
    require(projection["source_digest"](parts) == projection["SOURCE"], "Review changed restore planner")
    for name, text in parts.items():
        require((work / name).read_text() == text, f"Changed {name} projection")
    for local, staged in (("driver.rs", "main.rs"), ("extract.rs", "parser/src/main.rs")):
        require((work / staged).read_bytes() == (HERE / local).read_bytes(), f"Changed {local}")
    units = projection["read_units"](work)
    digest = projection["digest"]
    for name, key in (("ExtractedPlan", "PLAN"), ("ExtractedFollow", "FOLLOW")):
        require(digest(units[name]) == projection[key], f"Changed {name}")
    observations = (work / "ObservedPlan.lean").read_text()
    require(digest(observations) == projection["OBSERVED"], "Changed compiled restore observations")
    bad = work / "negative"
    bad.mkdir()
    seen = set()
    for module in MODULES:
        src = module + ".lean"
        if module not in units and module != "ObservedPlan":
            shutil.copyfile(HERE / src, work / src)
        obj = module + ".olean"
        output = bridge["run"]([*bridge["LEAN"], "-o", obj, src], work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, module))
        shutil.copyfile(work / obj, bad / obj)
    require(seen == REQUIRED, f"Changed restore results {sorted(seen ^ REQUIRED)}")
    controls(work, bad, units, observations)
    print(f"Checked {len(seen)} restore results, {len(ORIGINAL)} altered decisions and "
          f"{len(FALSE_CLAIMS)} false claims.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
