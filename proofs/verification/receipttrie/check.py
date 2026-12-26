"""Kernel checks for receipt order, framing, grouping and scratch space."""

from hashlib import sha256
from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
projection = runpy.run_path(str(HERE / "project.py"))
require = bridge["require"]
MODULES = (
    "ReceiptSource ReceiptKeys ReceiptOrder ReceiptIntervals ReceiptBranches ReceiptBuffer "
    "ReceiptSpace ReceiptBuild ReceiptChecks ReceiptObserved ReceiptExamples"
).split()
REQUIRED = {"Ghost.ReceiptTrie." + name for name in (
    "Before.append Before.push Before.noPrefix widthBounds widthMono fixedNext fixedBefore "
    "openingPath digitOrder digitCount digitLimit keyBounds keptWidth tailBytes clientKey slotBounds "
    "rankBounds canonicalOrder sorted visitSplit visitsAll adaptersOnce "
    "Before.strict baselineSorted sameAsSort Before.strip Before.heads firstDifference between commonInterval "
    "tailsOrdered noTerminal runsExact nextRun runGroups inputValid validTails branchPartition "
    "branchCoverage childValid pairsSize compactSize compactHead compactRlp fillExact suffixExact "
    "childExact referenceWidth headerBounds finishedRefs pathSize valueSize parentSize parentsSize "
    "currentSize depthLimit scratchLength uniqueIndex lookupExact spanAll sameNode sameRoot "
    "checkedIff mismatched pushExact topicState topicsPreserved inlinePair "
    "topicCases keyCases rankCases headerCases pathCases rootCases intervalCases"
).split()}


def compile_module(work, name):
    return bridge["run"]([*bridge["LEAN"], "-o", name + ".olean", name + ".lean"], work,
                         LEAN_PATH=str(work))


def main(work):
    require(sha256(projection["CLIENT"].read_bytes()).hexdigest() == projection["PIN"],
            "Changed Rust receipt source")
    require((work / "ReceiptSource.lean").read_text() == projection["opening"](),
            "Changed opening encoding")
    require(sha256((work / "ReceiptObserved.lean").read_bytes()).hexdigest() == projection["OBSERVED"],
            "Changed compiled observations")
    seen = set()
    for name in MODULES:
        path = work / (name + ".lean")
        generated = name in ("ReceiptSource", "ReceiptObserved")
        if not generated:
            source = HERE / path.name
            if not path.exists():
                shutil.copyfile(source, path)
            require(path.read_bytes() == source.read_bytes(), f"Changed {path.name}")
        output = compile_module(work, name)
        if generated:
            require(not output.strip(), f"Unexpected output in {name}")
        else:
            seen.update(bridge["check_axioms"](output, name))
    require(seen == REQUIRED, f"Changed kernel results {sorted(REQUIRED ^ seen)}")
    bad = work / "negative"
    bad.mkdir()
    for name in MODULES:
        obj = work / (name + ".olean")
        shutil.copyfile(obj, bad / obj.name)
    claims = (
        ("ZeroFirst", "visits 2 = [0, 1]", "placing index zero first"),
        ("ShortKey", "indexKey 128 = [8, 0]", "a missing length byte at index 128"),
        ("HighByte", "(indexKey (2^64 - 1)).length = 16", "truncating the longest index"),
        ("WrongRank", "slot 129 127 = 128", "skipping zero at rank 127"),
        ("SkippedRead", "adapters 3 = [1, 2]", "a missing adapter read"),
        ("TooFar", "shared [8,1,8,0] [8,1,8,1] = [8,1,8,0]", "an extension past the split"),
        ("Merged", "(runs 0 16 [[0,1],[8,0]]).1[0]? = some [[0,1],[8,0]]", "a merged branch"),
        ("WrongLeaf", "encodePath true [] = [0]", "an extension flag on a leaf"),
        ("Long55", "header 128 55 = [184,55]", "long encoding of a 55-byte value"),
        ("Short56", "header 192 56 = [248]", "a missing list length"),
        ("Inline32", "reference (fun _ => [7]) (List.replicate 32 0) = List.replicate 32 0",
         "inlining a 32-byte node"),
        ("Overwrite", "publish (fun _ => []) [9] [1] = [193,1]", "losing the parent prefix"),
        ("TopicLost", "visitTopics [1,2,3] = [2,3]", "losing a topic when spilling"),
        ("WrongRoot", "checkedBytes (fun _ => [1]) [] [2] [[3]] = some [[3]]",
         "returning bytes under the wrong root"),
    )
    bridge["reject_examples"](bad, "import ReceiptExamples\nopen Ghost.ReceiptTrie\n", claims)
    shutil.copyfile(HERE / "ReceiptExamples.lean", bad / "ReceiptExamples.lean")
    for name in projection["CONTROLS"]:
        shutil.copyfile(work / (name + ".lean"), bad / "ReceiptObserved.lean")
        require(not compile_module(bad, "ReceiptObserved").strip(), "Unexpected control output")
        bridge["must_reject"](bad, "ReceiptExamples.lean", f"the {name} variant")
    print(f"Checked {len(seen)} receipt trie results, {len(claims)} false claims and "
          f"{len(projection['CONTROLS'])} changed-source controls.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
