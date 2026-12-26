"""Check the shared recovery lemmas, new kernel proofs and native observations."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
projection = runpy.run_path(str(HERE / "project.py"))
require = bridge["require"]

MODULES = (
    "RecoveryLinks ExtractedData DataIndex DataRecord DataStream DataReplay DataTrial "
    "DataLifecycle DataOpenings DataSpends DataFixtures ObservedData"
).split()

REQUIRED = {"Ghost.DataRecovery." + name for name in (
    "absentIff acceptedBlock acceptedLeaf alignedLow allCallbacks allSpends anyAttemptRestores appendIff "
    "appendNote atReceipt attemptedWrites boundedSlot changesPurpose checkedIff completeFromGenesis "
    "composeWrites conflictsDeferred coversBoth decodedSpendIff deferredUntilReset derivesLocation "
    "emptyIndex entryIff eventMembership everyRecord exactAttempt exactRecovery exactTry exactlyAffected "
    "extendIndex extendOpeningHistory failureRetainsEverything finalIff fromGenesis ignoredAfterFreeze "
    "indexIff initialAligned insertIff lengthAfter linkIff logLimit logMembership outcomeCases "
    "partialReplay partialStep popInserted projectedAppend projectedBatch projectedBlock projectedWindow "
    "publicSuffix readPosition receiptBacked receiptFirst recordSuccess replacementAt replayAgreement "
    "replayCons replayFrozen replayed reportAt resetIndex retrySame sameAfterPrefix savedIndex "
    "seedIsSaved selectedExactly selectedOpenings selectedReset selectedWrite spendEventIff spendIff "
    "spentAt successIff successRetainsSelection successfulWrites throughPublicBlock "
    "unchangedOnReplacement unchangedSelection undoWrites uniqueBatch uniqueIf uniqueMarkers uniqueWindow "
    "unspentExactly writtenIndex wroteBlock"
).split()}
REQUIRED.update(f"Ghost.DataRecovery.native{i}" for i in range(10))

PRELUDE = "\nopen Ghost.DataRecovery Ghost.Recovery\n"
ORIGINAL = {
    "Capacity": "capacity = 1099511627775",
    "Full": "full 1 = false",
    "Pop": "pops 3 1 = true",
    "Slot": "purposeSlot 2 = 1",
    "Through": "through 9 9 = true",
    "Selection": "selected 9 9 = true",
    "Restart": "restart 1 0 = true",
    "Boundary": "checkNetwork 7 7 4 4 = false",
    "Reveal": "revealCode = 1",
    "Revoke": "revokeCode = 2",
    "Spend": "spendSize = 21",
    "Commit": "commitSize = 436",
}

FALSE_CLAIMS = (
    ("Repeats", "(trialCase false 1 0 [[1,1],[],[]])[1]? = some 2", "reporting the same opening twice"),
    ("ConflictRecord", "(trialCase false 1 0 [[1,15],[],[]]).head? = some 0", "accepting a conflicting length"),
    ("RowOrder", "(trialCase false 1 0 [[3,1],[],[]])[2]? = some 1", "sorting the recovered openings"),
    ("FirstSlot", "outcome seed.index 4 = (.spent 0, some 1)", "assigning the sentinel to a real spend"),
    ("ValueOrder", "outcome (insertAll predecessor seed.index [(1,2)]).index 1 = (.spent 1,some 1)",
     "using value order instead of receipt order"),
    ("MarkerOnly", "purpose (.spent 1) none = some 1", "inferring disclosure from a marker alone"),
    ("OldTip", "readAt ⟨1,3⟩ (report ⟨1,2⟩ .unspent none) = some (.unspent,none)",
     "reusing a status on another tip"),
    ("Replaced", "(trialCase true 1 0 [[],[]])[6]? = some 2", "keeping a discarded spend"),
    ("Moved", "(trialCase true 1 0 [[42,21],[]])[6]? = some 2", "missing a moved receipt"),
    ("Changed", "(trialCase true 1 0 [[41,22],[]])[7]? = some 1", "retaining a replaced reveal"),
    ("Suffix", "(trialCase true 1 0 [[6,8],[]])[1]? = some 5", "opening post-selection notes"),
    ("Quiet", "(trialCase true 1 6 [[],[]]).head? = some 0", "skipping a quiet block's marker root"),
    ("Selected", "(trialCase true 2 0 [[5,22],[],[21]])[26]? = some 3", "saving beyond the chosen boundary"),
    ("Aborted", "trialCase true 2 1 [[5,22],[],[21]] = [3,0,2,4,4,2,4,1,2,1]",
     "retaining writes from a failed trial"),
    ("NoMatch", "(trialCase false 1 0 [[10],[],[]]).head? = some 12", "rejecting an empty refresh"),
    ("FirstError", "(trialCase true 1 0 [[24,31],[]]).head? = some 5", "masking a receipt error with a duplicate"),
    ("Deferred", "(trialCase true 2 6 [[11],[],[]]).head? = some 11", "letting a note error hide a public root error"),
    ("OldError", "rolloverCase 11 true = [11,1]", "retaining an old tree's private error"),
    ("NewTree", "rolloverCase 11 false = [0,1,3]", "clearing a frozen tree's error after selection"),
)


def controls(work, bad):
    base = projection["load"](work, "ExtractedData.lean")
    baseline = "import ExtractedData\n" + PRELUDE
    baseline += "".join(f"example : {p} := by decide\n" for p in ORIGINAL.values())
    (bad / "Baseline.lean").write_text(baseline)
    bridge["run"]([*bridge["LEAN"], "Baseline.lean"], bad, LEAN_PATH=str(bad))
    require(set(ORIGINAL) == {c[0] for c in projection["CHANGES"]}, "Incomplete source controls")
    for label, _, _, _, before, after in projection["CHANGES"]:
        variant = work / label
        changed = projection["load"](variant, "ExtractedData.lean")
        require(changed == projection["alter"](base, before, after), f"Changed {label} translation")
        require(projection["load"](variant, "decisions.txt") != projection["load"](work, "decisions.txt"),
                f"No change in compiled {label} decision")
        name = f"Altered{label}.lean"
        (bad / name).write_text(changed + PRELUDE + f"example : {ORIGINAL[label]} := by decide\n")
        bridge["must_reject"](bad, name, f"the altered Rust {label} rule")
    bridge["reject_examples"](bad, "import DataFixtures\n" + PRELUDE, FALSE_CLAIMS)


def main(work):
    parts = projection["source"]()
    require(projection["source_digest"](parts) == projection["SOURCE"], "Review changed recovery source")
    for name, text in parts.items():
        require(projection["load"](work, name) == text, f"Changed {name} projection")
    for local, staged in (("driver.rs", "main.rs"), ("extract.rs", "parser/src/main.rs")):
        require((work / staged).read_bytes() == (HERE / local).read_bytes(), f"Changed {local}")
    for filename, pin in (("ExtractedData.lean", "TRANSLATION"), ("Residual.txt", "RESIDUAL"),
                          ("decisions.txt", "DECISIONS"), ("ObservedData.lean", "OBSERVED")):
        require(projection["digest"](projection["load"](work, filename)) == projection[pin], f"Changed {filename}")

    bad = work / "negative"
    bad.mkdir()
    seen = set()
    for module in MODULES:
        src, obj = module + ".lean", module + ".olean"
        if module not in ("RecoveryLinks", "ExtractedData", "ObservedData"):
            shutil.copyfile(HERE / src, work / src)
        out = bridge["run"]([*bridge["LEAN"], "-o", obj, src], work, LEAN_PATH=str(work))
        names = bridge["check_axioms"](out, module)
        if module == "RecoveryLinks":
            require(len(names) == 39, "Review imported recovery results")
        else:
            seen.update(names)
        shutil.copyfile(work / obj, bad / obj)
    require(seen == REQUIRED, f"Changed recovery results {sorted(seen ^ REQUIRED)}")
    controls(work, bad)
    print(f"Checked {len(seen)} data recovery results, {len(ORIGINAL)} altered decisions "
          f"and {len(FALSE_CLAIMS)} false claims.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
