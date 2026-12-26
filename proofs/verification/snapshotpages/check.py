"""Check the page model, compiled observations and failure controls in Lean."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
REQUIRED = {"Ghost.SnapshotPages." + name for name in (
    "packedBucketTag signedClipGuard selectedLength bucketArithmetic "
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
    "pathDifferential recordCoverage spillOffset spillDifferential scanDifferential scanCoverage "
    "successfulPrefix gapAfterPrefix stopAfterPrefix walkBound allReadsBound allReleases "
    "exactScanKey scanRoute decodeValidLeaf decodeInvalidLeaf unexpectedKey exactKey sameFetch "
    "sameLeafReads failedScan fallbackRead balancedFinish balancedFetch releasedBeforeReturn "
    "oneRelease scanReleaseCount onlyPointReads pointPrefix failedAtFront firstLeafFailure "
    "refusedAcquisition shortOrWrapped emptyRead orderedRange orderedDiskPage boundedScan "
    "rangeEquivalent samePageObservation pointValues samePageGroup readAllPages orderedSnapshot "
    "rootWindowCount denseRootCost "
    "rootBounds storedPage rootStep rootPlanCover rootBatchSize rootPrefix rootCoverage "
    "rootPosition tailIsPartial rootHit rootRetry rootIO rootLease rootLeaseBound "
    "rootSuffix rootAfterPrefix completeRootBatch missingRoot shortPageRebuild "
    "rootLeafRead resumeCopied rootBatchEquivalent rootAcquireFailure allRootBatches "
    "smallRootTable pageRootsEquivalent firstRootFailure rootTrialCoverage "
    "rootDifferential "
    "bucketRoute skipRange noSkippedRead duplicatePosition skipFailure successfulSkips "
    "skippedWord sameBucketWord skippedBalanced seekBalanced skippedBound seekBound "
    "seekKeepsScan acceptedTag leafBeforeTag checkedBucketRecord bucketStop bucketBalanced "
    "sameBucketWalk bucketOnlyPoints firstBucketFailure acceptedPositions stepBound "
    "bucketBound placePerm placeSorted sortedPerm sortedHits retainedHits selectedHit "
    "selectedBits selectedOrder atMostLast clippedPrefix finalBucket tagBits refusedBucket "
    "bucketRelease sparseBucket sameBucket scanLimits bucketPageEquivalent acceptedBucketPage "
    "bucketPageFailure selectedScanLimits readThrough orderedBucketTrace laterHits stableFetch "
    "stableSkipped stableSeek stableBucketWalk anchoredBucketRead bucketTrialCoverage "
    "bucketDifferential"
).split()}


def reject_changes(work):
    # Change only a projected constant. Keep the Go files and the reviewed
    # definitions untouched. The corresponding boundary must become false.
    layout = (work / "PageLayout.lean").read_text()
    for name, old, new, claim in [
        ("RootSize", "rootLimit : Nat := 4096", "rootLimit : Nat := 4097",
         "rootEnd 4096 9000 = 8192"),
        ("RootFloor", "count / pageLeaves", "(count + pageLeaves - 1) / pageLeaves",
         "fullRoots 4097 = 1"),
        ("BucketSpan", "bucketLimit : Nat := 8192", "bucketLimit : Nat := 8191",
         "bucketDense 4096 0 16383 = true"),
        ("BucketDensity", "span ≤ 4*size", "span ≤ 3*size",
         "bucketDense 8 1 32 = true"),
        ("Threshold", "scanThreshold : Nat := 8", "scanThreshold : Nat := 9",
         "scanEligible 8 true = true"),
        ("Suffix", "suffixBytes : Nat := 4", "suffixBytes : Nat := 5",
         "scanKey 6 2 true 77 77 = true"),
    ]:
        require(layout.count(old) == 1, f"Missing projected constant {old}")
        test = f"ChangedPage{name}.lean"
        (work / test).write_text(layout.replace(old, new) +
                                 f"\nopen Ghost.SnapshotPages\nexample : {claim} := by decide\n")
        bridge["must_reject"](work, test, f"changing {old} to {new}")


def main(work):
    seen = set()
    for name in ("PageTypes", "PageLayout", "PagePartition", "PageHistory", "PageReplies",
                 "PageNotes", "PageHints", "PageWitness", "PageEquivalence", "PageRead",
                 "PageLease", "PageRanges", "PageReadRows", "PageRows", "PageCases",
                 "PageRootBatch", "PageRootCopy", "PageRootRead", "PageRootRows", "PageRootTrials",
                 "PageBucketScan", "PageBucketRead", "PageBucketPlan", "PageBuckets",
                 "PageBucketAnchor", "PageBucketTrials", "PageBucketRows", "PageBucketChecks"):
        path = work / f"{name}.lean"
        source = HERE / path.name
        if name not in {"PageLayout", "PageRows", "PageReadRows", "PageRootRows", "PageBucketRows"}:
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"Review {name} against the node")
        result = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                               work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](result, name))
    require(seen == REQUIRED, f"Changed snapshot page results {sorted(seen ^ REQUIRED)}")

    for name, claim in [
        ("BucketShort", "bucketDense 7 0 6 = true"),
        ("BucketDensity", "bucketDense 8 0 32 = true"),
        ("BucketSpan", "bucketDense 5000 0 16384 = true"),
        ("BucketTag", "tagWithin 1 3 3 = false"),
        ("BucketOrder", "(bucketPlan 20 1 3 [5,1,4,4,0]).positions = [1,4,5]"),
        ("BucketCount", "(bucketPlan 9 2 0 [1,2,8,9]).positions = [2,8,9]"),
        ("BucketMore", "(clipBucket [1,2,3] 3).more = true"),
        ("BucketNext", "(clipBucket [4294967295,4294967295] 1).next = 4294967296"),
        ("BucketRepeat", "(seekBucket ⟨[],fun _ => .absent,fun _ => .exhausted⟩ true 5 4).actions = "
                         "[.advance 4]"),
        ("BucketSkip", "(seekBucket ⟨[],fun _ => .absent,fun _ => .failed 1⟩ true 7 8).actions = "
                       "[.advance 7,.release]"),
        ("RootThreshold", "scanEligible (fullRoots 32767) true = true"),
        ("RootBoundary", "rootEnd 4096 4103 = 8192"),
        ("RootTail", "rootTail 4097 = []"),
        ("RootWidth", "rootProbe ⟨[], fun _ => .absent, fun i => .key 4 [] i (.found [1])⟩ 0 = "
                      ".found [1]"),
        ("RootGap", "(copyRoots ⟨[], fun _ => .absent, fun _ => .exhausted⟩ [3,4]).pending = [4]"),
        ("RootFailure", "(copyRoots ⟨[], fun _ => .absent, fun _ => .failed 1⟩ [3,4]).actions = "
                        "[.advance 3,.advance 4,.release]"),
        ("Short", "scanEligible 7 true = true"),
        ("Threshold", "scanEligible 8 true = false"),
        ("Wrapped", "scanEligible 4096 false = true"),
        ("Stem", "scanKey 6 2 false 12 12 = true"),
        ("Gap", "scanKey 6 2 true 9 10 = true"),
        ("Suffix", "scanKey 7 2 true 2 2 = true"),
        ("Cleanup", "(walk ⟨[], fun _ => .absent, fun _ => .exhausted⟩ true [2,3]).actions = "
                    "[.advance 2, .point 2, .release]"),
        ("Stop", "(walk ⟨[], fun _ => .absent, fun _ => .failed 1⟩ true [2,3]).actions = "
                 "[.advance 2, .release, .point 2]"),
        ("Double", "(walk ⟨[], fun _ => .absent, fun _ => .exhausted⟩ true [2]).actions.count "
                   ".release = 2"),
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
            "import PageCases\nimport PageBucketChecks\nimport PageRootTrials\nopen Ghost.SnapshotPages\n"
            "def accepted : Except HintError HintInput → Bool\n"
            "  | .ok _ => true\n  | .error _ => false\n"
            f"example : {claim} := by decide\n")
        bridge["must_reject"](work, test, claim)
    reject_changes(work)
    print(f"Checked {len(seen)} results for restore snapshot pages.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
