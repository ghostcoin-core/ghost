"""Kernel checks for marker storage preservation."""

import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "PairedPaths PlannedWrites PathOrder SlotLayout SlotTables SlotBuffers SlotInsert "
    "WriteLayout WriteRules StorageFrames WriteHistory StorageDomains StorageRows StorageCases "
    "SearchLayout SearchBits SearchWalk SearchTree SearchNeighbor SearchSplice SearchReferences "
    "SearchSparse SearchCommit SearchRead SearchAnswer SearchInsert SearchNext SearchRows "
    "SearchCases "
).split()
REQUIRED = {"Ghost.Writes." + name for name in (
    "reviewed separated projected familyReserved own other elsewhere fixedQuiet otherKey oneWrite "
    "manyWrites table frozenStops readOnly localWrite contextSafe frameWrite isolated cannotShare "
    "staticCallee refused vmSegment exactCount exactWord occupiedWord monotone once unchanged "
    "retained everyMarker domains harmless metadataQuiet separatedEdits guardedAndStored nested "
    "observedWrite preserved scopeRestored allTrials retainedExample chargedAfterClear "
).split()}
REQUIRED.update("Ghost.Writes.Paired." + name for name in (
    "lengthLe xorZero samePosition within siblingDistinct lowerValue sharedRead addedValue belowFork "
    "orderAppend valueAppend remembered noReorder overwritten untouched moveShared "
    "levelSplit sharedKeys distinctKeys plannedValues pathEquivalence branchCapacity parentSavings rootIndex lowRead "
).split())

REQUIRED.update("Ghost.Writes.IndexSlots." + name for name in (
    "positionBytes sameBytes sameSlot dimensions filled outside allocated fixedBudget nodeBound "
    "branchBound upperPair criticalRange nodeFallback branchFallback hitOrFallback sameAddress "
    "trailSize pathAppend pathGrowth samePath walkChecks nilReads sameRead firstStage overwrite "
    "samePending fits noMissing orderOnce sameRoutine allAccesses fieldLayout nodePath headCount "
    "linkCount nodeCount insertCount writeCapacity maximum allEdits samePlan fullInsert "
).split())
REQUIRED.update("Ghost.Writes.Search." + name for name in (
    "byteOrder halve shorter sameTurn keyOrder common diffLength equalBits differentBit "
    "firstDifference traceHead lastTurn descend stop fullPath maximumIn resultIn limits maxBound "
    "matching branchesAgree chosenTurn walkBound splitValid goesLeft goesRight stoppedAbove "
    "continued leftCase rightCase allApart modeHigh predecessor duplicate everyQuery positiveQuery "
    "selected joinMembers allMembers divided remainsOrdered surrounding moveLast insertHere "
    "pointerUpdate newNames inventory noClash covered changed oneValue initial base freeId "
    "emptyKey duplicateKey canonicalLow foundGap sparseAfter replay reads listedWrites "
    "commitResult onlyIndex outsideHeader streamIndex graphWritten storedView target children "
    "leafWord branchWord pointerWidth liveWalk liveMax presentSpot selectedSpot earlierSpot "
    "precedingWords pointerWords decision prepared readLow readBelow referenceWords bothCells "
    "searchToInsert keyNamed keyWritten headerKey streamKey hasIncoming readKeys nextView "
    "liveNeighbor aligned exampleTree recordedWords exampleView recordedSearch recordedLow "
    "changesRoot changesSubtree reachesDuplicate "
).split())


def changed_sources(work):
    # First verify each witness on the selected source. Require a failure in
    # the intended theorem and a false witness on each edited source.
    changes = (
        ("pair", "nodeColumns : Nat := 2", "nodeColumns : Nat := 1",
         "SlotTables", "upperPair", "nodeHit 40 1 = true"),
        ("top", "level ≤ depth", "level < depth",
         "SlotTables", "nodeBound", "nodeHit 40 0 = true"),
        ("branch", "id < branchRows", "id ≤ branchRows",
         "SlotTables", "branchBound", "branchHit 16 0 = false"),
        ("rows", "branchRows : Nat := 16", "branchRows : Nat := 8",
         "SlotTables", "criticalRange", "branchHit 15 2 = true"),
        ("leaf", ".leaf i field => [1]", ".leaf i field => [5]",
         "SlotTables", "sameBytes", "parts (.leaf 1 2) = [1,0,0,0,0,1,2]"),
        ("count", "reserve : Nat := 92", "reserve : Nat := 91",
         "SlotInsert", "writeCapacity", "reserve = 92"),
        ("trail", "scratch : Nat := 16", "scratch : Nat := 8",
         "SlotBuffers", "trailSize", "scratch = 16"),
        ("field", "extraField : Nat := 3", "extraField : Nat := 4",
         "SlotInsert", "fieldLayout", "extraField = 3"),
    )
    reject_changes(work, changes, "IndexSlots", ["SlotLayout", "SlotTables", "SlotBuffers", "SlotInsert"])


def search_sources(work):
    changes = (
        ("bits", "testBit (7 - i % 8)", "testBit (i % 8)",
         "SearchBits", "byteOrder", "turn (2^255) 0 = true"),
        ("scan", "a == b", "a != b",
         "SearchBits", "firstDifference", "scanning true true = true"),
        ("split", "decide (i < d)", "decide (i ≤ d)",
         "SearchWalk", "traceHead", "advance 7 7 = false"),
        ("subtree", "fromSubtree (dir : Bool) : Bool := dir", "fromSubtree (dir : Bool) : Bool := !dir",
         "SearchNeighbor", "everyQuery", "fromSubtree true = true"),
        ("latest", "skip (dir : Bool) : Bool := !dir", "skip (dir : Bool) : Bool := dir",
         "SearchWalk", "lastTurn", "skip false = true"),
        ("spent", "found == key", "found != key",
         "SearchNeighbor", "duplicate", "spent 7 7 = true"),
        ("again", "Bool := duplicate", "Bool := !duplicate",
         "SearchNeighbor", "everyQuery", "repeatWalk true = true"),
        ("right", "rightmost (_left right : α) : α := right", "rightmost (left _right : α) : α := left",
         "SearchTree", "maximumIn", "rightmost 1 2 = 2"),
        ("earlier", "earlier (left _right : α) : α := left", "earlier (_left right : α) : α := right",
         "SearchNeighbor", "predecessor", "earlier 1 2 = 1"),
    )
    reject_changes(work, changes, "Search",
                   ["SearchLayout", "SearchBits", "SearchWalk", "SearchTree", "SearchNeighbor"])


def reject_changes(work, changes, namespace, modules):
    layout = modules[0]
    preamble = f"open Ghost.Writes.{namespace}\n"
    tests = [f"example : {case[-1]} := by decide\n" for case in changes]
    (work / "Witness.lean").write_text(
        f"import {layout}\n" + preamble + "".join(tests))
    run([*bridge["LEAN"], "Witness.lean"], work, LEAN_PATH=str(work))
    original = (work / f"{layout}.lean").read_text()
    for (label, before, after, target, theorem, _), test in zip(changes, tests):
        changed = work / label
        require(original.count(before) == 1 and
                (changed / f"{layout}.lean").read_text() == original.replace(before, after),
                f"Wrong {label} control projection")
        if namespace == "Search":
            for name in ("SlotLayout", "PairedPaths"):
                shutil.copyfile(work / f"{name}.olean", changed / f"{name}.olean")
        if target == "SlotInsert":
            for name in ("PairedPaths", "PlannedWrites", "PathOrder"):
                shutil.copyfile(work / f"{name}.olean", changed / f"{name}.olean")
        for name in modules:
            if name == target:
                break
            if name != layout:
                shutil.copyfile(HERE / f"{name}.lean", changed / f"{name}.lean")
            run([*bridge["LEAN"], "-o", f"{name}.olean", f"{name}.lean"], changed,
                LEAN_PATH=str(changed))
        src = f"{target}.lean"
        body = (HERE / src).read_text()
        start = body.index(f"theorem {theorem} ")
        end = body.index("\n\n", start)
        lo, hi = body[:start].count("\n") + 1, body[:end].count("\n") + 1
        code = body + "\n" + preamble
        (changed / src).write_text(code + test)
        result = subprocess.run([*bridge["LEAN"], src], cwd=changed,
                                env={**os.environ, "LEAN_PATH": str(changed)},
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        log = result.stdout
        errors = re.findall(rf"^{target}\.lean:(\d+):\d+: error: ", log, re.M)
        witness = f"{src}:{code.count(chr(10))+1}:"
        require(result.returncode == 1 and any(lo <= int(line) <= hi for line in errors)
                and re.search(rf"^{re.escape(witness)}\d+: error: Tactic .decide. proved", log, re.M)
                and "\nis false\n" in log, f"Expected failure of {label} in {theorem} and its witness.\n{log}")
        print(f"Changed {label} projection failed {theorem} and its witness.")


def wrong_claims(bad):
    bridge["reject_examples"](bad, "import SlotInsert\nopen Ghost.Writes.IndexSlots\n", (
        ("CountTag", "parts .count = [1]", "using a leaf slot for the count"),
        ("NodeLast", "nodeHit 40 1 = false", "missing the last node row"),
        ("NodeMiss", "nodeHit 41 0 = true", "indexing a nonexistent node row"),
        ("NodePair", "nodeHit 0 2 = true", "indexing a third node column"),
        ("BranchMiss", "branchHit 16 0 = true", "indexing the seventeenth branch"),
        ("BranchField", "branchHit 0 3 = true", "indexing a fourth branch field"),
        ("Trail", "((List.range 17).foldl push {}).grew = false", "fitting 17 steps in 16 slots"),
        ("NilRead", "lookup (fun _ => 5) none 1 = 0", "losing a state read before allocation"),
        ("LocalRead", "lookup (fun _ => 5) (stage none (1,0)) 1 = 5", "losing a planned zero"),
        ("Prior", "(pending ([(2,1),(1,2),(2,3)].foldl stage none)).order = [1,2]",
         "reordering an overwritten key"),
        ("Value", "flush (pending ([(2,1),(1,2),(2,3)].foldl stage none)) = [(2,1),(1,2)]",
         "flushing the earlier value"),
        ("Space", "reserve = 91", "reserving one fewer slot than the largest plan"),
    ))


def wrong_search(bad):
    # Check every rejection by line number so an unrelated error or a
    # resource limit cannot stand in for the intended false claim.
    claims = [
        "turn (2^255) 0 = false",
        "scan (64 <<< 248) (80 <<< 248) 0 width = 4",
        "ref (.leaf ⟨2,0⟩) = 5",
        "ref sample = 4",
        "(maximum sample).pos = 3",
        "maxWords observed observedLimit 7 width = some 1",
        "belowWords observed observedLimit (1 <<< 248) = some 1",
        "belowWords observed observedLimit (80 <<< 248) = some 2",
        "belowWords observed observedLimit (64 <<< 248) = some 1",
        "lowWords observed observedLimit (48 <<< 248) = some ⟨3,3,.branch 1 2,2⟩",
        "lowWords observed observedLimit (64 <<< 248) = some ⟨3,3,.branch 1 2,9⟩",
        "lowWords observed observedLimit (80 <<< 248) = some ⟨3,7,.branch 4 1,4⟩",
        "lowWords observed observedLimit (255 <<< 248) = some ⟨4,0,.indexRoot,0⟩",
        "lowWords observed observedLimit (33 <<< 248) = none",
    ]
    head = "import SearchCases\nopen Ghost.Writes.Search\n"
    (bad / "SearchReject.lean").write_text(head + "".join(
        f"example : {claim} := by decide\n" for claim in claims))
    result = subprocess.run([*bridge["LEAN"], "SearchReject.lean"], cwd=bad,
                            env={**os.environ, "LEAN_PATH": str(bad)},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    lines = re.findall(r"^SearchReject\.lean:(\d+):\d+: error: Tactic .decide. proved",
                       result.stdout, re.M)
    first = head.count("\n") + 1
    require(result.returncode == 1 and list(map(int, lines)) == list(range(first, first+len(claims)))
            and result.stdout.count(": error:") == result.stdout.count("\nis false\n") == len(claims),
            "Expected false ordered search claims only.\n" + result.stdout)
    print(f"Rejected {len(claims)} false ordered search claims.")


def main(work):
    for file in ("WriteLayout.lean", "SlotLayout.lean", "StorageRows.lean",
                 "SearchLayout.lean", "SearchRows.lean"):
        require((work / file).is_file(), f"Run the storage projector for {file}")
    # Rebuild the existing sparse index and link lemmas and check their
    # reported dependencies before using them in the search proof.
    imports = (
        "MarkerStep SpendOnce OpeningLayout FieldLaw RevealEquations Conservation Opening "
        "NodeWire Wire Retained Accounting Leaf Membership Interval Index IndexKeys LinkInsert"
    ).split()
    for name in imports:
        base = HERE.parent / "links" if name in ("IndexKeys", "LinkInsert") else HERE.parent
        source = base / f"{name}.lean"
        shutil.copyfile(source, work / source.name)
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", source.name], work,
                     LEAN_PATH=str(work))
        bridge["check_axioms"](output, name)
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        source = HERE / path.name
        if not path.exists():
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"{name} differs from the node")
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", path.name], work,
                     LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, name))
    require(REQUIRED == seen, f"Changed kernel results {sorted(REQUIRED ^ seen)}")
    bad = work / "negative"
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    bridge["reject_examples"](bad, "import StorageCases\nopen Ghost.Writes\n", (
        ("Sstore", "codeSSTORE ∈ blocked", "claiming frozen frames forbid all writes"),
        ("Delegate", "codeDELEGATECALL ∉ blocked", "allowing a frozen delegate call"),
        ("Marker", "(store charged inner.self 17 0 charge.slot).toNat = 0",
         "clearing the charged coin with a local contract write"),
        ("Registry", "accountOf .registry = marker .coin",
         "placing the key registry in the coin marker account"),
        ("Metadata", "(domain .coin ++ [0]).head? = (otherDomain .coin .links ++ [0]).head?",
         "sharing the index tag with an ordinary marker"),
        ("Local", "(written 1 0 (inner.self,1)).toNat = 5",
         "retaining the previous local word after a committed clear"),
        ("Separation", "marker .data = marker .coin", "aliasing the two marker accounts"),
    ))
    for name, claim, reason in (
        ("Fork", "fork 7 8 = 3", "merging the paths before they agree"),
        ("LastWrite", "value (0,0) 0 [((0,0), 1), ((0,0), 2)] = 1",
         "keeping the stale shared slot"),
        ("Reorder", "order [] [((0,0), 3), ((1,0), 5), ((0,0), 8)] = [(1,0), (0,0)]",
         "moving the overwritten slot to the end"),
    ):
        (bad / f"{name}.lean").write_text(
            "import PathOrder\nopen Ghost.Writes.Paired\n"
            f"example : {claim} := by decide\n")
        bridge["must_reject"](bad, f"{name}.lean", reason)
    wrong_claims(bad)
    wrong_search(bad)
    changed_sources(work)
    search_sources(work)
    print(f"Checked {len(seen)} storage preservation results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
