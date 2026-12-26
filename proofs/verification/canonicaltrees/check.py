"""Check the native tree proofs, compiled observations and rejection controls."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
projection = runpy.run_path(str(HERE / "project.py"))
require = bridge["require"]

MODULES = (
    "TreeShared ExtractedTree TreeFrontier TreePrefix TreeWrite TreeJournal TreeFork "
    "TreeFollow TreeRetention TreeKeep TreeRoute TreeReuse TreeFixtures ObservedTree"
).split()

REQUIRED = {"Ghost.CanonicalTrees." + name for name in (
    "acceptedState advanceAll advanceEdge allDigests allValid appendEdge applySuccess attachIff blockIff "
    "candidateIff carryBound checkGrows checkedHeight checkedRootValid checkedWork checkpointAvailable "
    "coinCount combinedValid commonIff comparedExactly cutJournal depthAgrees eachBlock earliestIff "
    "emptyValid extendsStale filtered foldCount followWithFrontier freshCost genesisSound greatest "
    "growsSelf growsTrans identicalFollow idle indexedHash inspectNotSnapshot journalGrows keepGateIff "
    "keptIff lastMatchReverse laterExactly laterListsFirst latestPrefix losingBranch maintained neverMore "
    "nextUnused noAncestor noPrefixMatch noRollover orderedIff partialCoins partialRun partialSpends "
    "partialWrite prefixCorrect priorSplit publishedHash publishedWindow publishesTip pushValid "
    "rangePrefix refusedUnchanged rejectedCursor rejectedQuery rejectedSplit replaceIff replayAccepts "
    "replayOld restoreBoth retainedDepth retainedIsDrop reuseCorrect rewindPrefix rewindToAncestor "
    "rollback rolled room rootAgreement rootIff runAccepted sameCheck sameCommitments sameRun "
    "snapshotWins spendGate splice splitJournal statusForIff stopped successReport tipHeight tipIndexed "
    "twoPass unspentExactly unspentIff warmCost"
).split()}
REQUIRED.update(f"Ghost.CanonicalTrees.native{i}" for i in range(16))

PRELUDE = "\nopen Ghost.CanonicalTrees\n"
ORIGINAL = {
    "Depth": "depth = 32",
    "Capacity": "capacity = 4294967296",
    "Sentinel": "sentinelLimit = 1099511627775",
    "Window": "defaultWindow = 64",
    "Rollover": "fill 0 = false",
    "Tie": "keepOld 4 4 = true",
    "Checkpoint": "tailStart 1 8 4 = 4",
    "Retained": "remember 3 3 = false",
    "Journal": "changed 0 1 = true",
    "Count": "sameCount 3 3 = true",
    "Start": "afterSnapshot 3 = 4",
    "Later": "missingList 4 5 = true",
    "Reuse": "reusable 1 = false",
    "Coin": "coinDiff 4 5 = true",
    "Index": "indexDiff 4 5 = true",
    "Marker": "markerDiff 4 5 = true",
}

FALSE_CLAIMS = (
    ("FirstRead", "evaluations false [make 6 1 0 0] = 0", "reusing a root across calls"),
    ("SpendOnly", "evaluations false [make 6 1 0 0,make 6 2 0 14] = 2", "refolding after only a spend"),
    ("Append", "evaluations false [make 6 1 0 0,make 6 2 0 1] = 1", "reusing a root after an append"),
    ("OldPrefix", "locate 5 (fun n => n == 3 || n == 4) = some 3", "returning the first matching prefix"),
    ("LateReset", "global (prepare ⟨2,capacity,Ghost.Opening.Frontier.blank,true⟩) = 0",
     "resetting the global position on rollover"),
    ("TieWins", "retain [1,2] [3] = false", "switching on equal work"),
    ("WrapPrior", "retain [2^128-1,1] [1] = false", "wrapping old work instead of keeping the branch"),
    ("WrapNew", "retain [1] [2^128-1,3] = false", "accepting an overflowing replacement"),
    ("Reversed", "(followCase 3 3 2 3 0 [34,0]).take 6 = [2,3,3,66,65,64]",
     "reporting lost blocks newest first"),
    ("OldFork", "(followCase 2 3 2 0 0 [0,0,0,0]).head? = some 2", "replacing below the checkpoint"),
    ("Missing", "(followCase 2 3 2 5 0 [0,0,0,0]).head? = some 5", "classifying a missing link as too deep"),
    ("LateBlock", "(followCase 4 3 2 0 15 [34,0,25,0]).head? = some 2", "accepting unordered blocks"),
    ("Short", "(followCase 4 3 2 0 16 [34,0,25,0]).head? = some 2", "accepting a truncated replacement"),
    ("Partial", "(followCase 4 3 2 0 11 [34,0,25,0]).drop 3 ≠ summaryOf (saved 4)",
     "retaining partial writes after a duplicate marker"),
    ("QuietCoin", "(followCase 3 6 1 6 12 [1,14,40]).head? = some 1",
     "skipping the coin root after a marker-only block"),
    ("QuietIndex", "(followCase 3 6 1 6 13 [1,14,40]).head? = some 1",
     "skipping the index root in a data-only block"),
    ("QuietMarker", "(followCase 3 6 1 6 14 [1,14,40]).head? = some 1",
     "skipping the marker root in a data-only block"),
    ("LaterFirst", "inspect 5 7 [⟨none,[5]⟩,⟨none,[5]⟩] = .later 8", "reporting the second occurrence"),
    ("Missed", "(keepCase 1 3 0).head? = some 0", "missing a later spend"),
    ("NoAppend", "(keepCase 6 3 0).head? = some 0", "treating a spend without an append as unspent"),
    ("Priority", "keepCase 3 2 7 = [7]", "masking a later digest error with a witness error"),
    ("SpentFirst", "(keepCase 3 2 5).head? = some 1", "using membership before validating all later lists"),
    ("TipChanged", "(keepCase 1 8 0)[7]? = some 1", "using the result after a tip replacement"),
    ("MarkerChanged", "(keepCase 1 8 0)[5]? = some 1", "using the result for a different marker"),
)


def controls(work, bad):
    base = projection["load"](work, "ExtractedTree.lean")
    baseline = "import ExtractedTree\n" + PRELUDE
    baseline += "".join(f"example : {p} := by decide\n" for p in ORIGINAL.values())
    (bad / "Baseline.lean").write_text(baseline)
    bridge["run"]([*bridge["LEAN"], "Baseline.lean"], bad, LEAN_PATH=str(bad))
    require(set(ORIGINAL) == {c[0] for c in projection["CHANGES"]}, "Incomplete source controls")
    for label, _, _, _, before, after in projection["CHANGES"]:
        variant = work / label
        changed = projection["load"](variant, "ExtractedTree.lean")
        require(changed == projection["alter"](base, before, after), f"Changed {label} translation")
        require(projection["load"](variant, "decisions.txt") != projection["load"](work, "decisions.txt"),
                f"No change in compiled {label} decision")
        name = f"Altered{label}.lean"
        (bad / name).write_text(changed + PRELUDE + f"example : {ORIGINAL[label]} := by decide\n")
        bridge["must_reject"](bad, name, f"the altered Rust {label} rule")
    bridge["reject_examples"](bad, "import TreeFixtures\n" + PRELUDE, FALSE_CLAIMS)


def main(work):
    parts = projection["source"]()
    require(projection["source_digest"](parts) == projection["SOURCE"], "Review changed tree source")
    for name, text in parts.items():
        require(projection["load"](work, name) == text, f"Changed {name} projection")
    for local, staged in (("driver.rs", "main.rs"), ("extract.rs", "parser/src/main.rs")):
        require((work / staged).read_bytes() == (HERE / local).read_bytes(), f"Changed {local}")
    for filename, pin in (("ExtractedTree.lean", "TRANSLATION"), ("Residual.txt", "RESIDUAL"),
                          ("decisions.txt", "DECISIONS"), ("ObservedTree.lean", "OBSERVED")):
        require(projection["digest"](projection["load"](work, filename)) == projection[pin], f"Changed {filename}")

    bad = work / "negative"
    bad.mkdir()
    seen = set()
    for module in MODULES:
        src, obj = module + ".lean", module + ".olean"
        if module not in ("TreeShared", "ExtractedTree", "ObservedTree"):
            shutil.copyfile(HERE / src, work / src)
        out = bridge["run"]([*bridge["LEAN"], "-o", obj, src], work, LEAN_PATH=str(work))
        names = bridge["check_axioms"](out, module)
        if module == "TreeShared":
            require(len(names) == 23, "Review imported tree results")
        else:
            seen.update(names)
        shutil.copyfile(work / obj, bad / obj)
    require(seen == REQUIRED, f"Changed tree results {sorted(seen ^ REQUIRED)}")
    controls(work, bad)
    print(f"Checked {len(seen)} canonical tree results, {len(ORIGINAL)} altered decisions "
          f"and {len(FALSE_CLAIMS)} false claims.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
