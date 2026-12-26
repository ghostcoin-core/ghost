"""Kernel-check mixed settlement after the fresh private settlement run."""

from pathlib import Path
import runpy
import shutil
import sys


HERE = Path(__file__).resolve().parent
previous = runpy.run_path(str(HERE.parent / "privatesettlement/check.py"))
compile_module = previous["compile_module"]
require = previous["require"]
MODULES = (
    "FileReserve MixedItem MixedLedger MixedBounds MixedValue MixedRetain MixedBlock MixedChain "
    "MixedSupply MixedOpening MixedPrice MixedOrder MixedReceipts MixedRead MixedNonce "
    "MixedEvents MixedChecks MixedEvidence MixedBranch MixedControls"
).split()
REQUIRED = {"Ghost.DataFlow." + name for name in (
    "Agrees.hidden Effect.cons Keeps.same Keeps.trans Kept.same Kept.trans Sample.applied "
    "Sample.bothKinds Sample.chosenSound Sample.distinct Sample.feeBound Sample.finalMoney "
    "Sample.noOutstanding Sample.oldMoney Sample.oldState Sample.priorBranch Sample.priorSound "
    "Sample.priorSupply Sample.reopened Sample.reordered Sample.replacementBranch "
    "Sample.selectedSupply Sample.switched Trace.backing Trace.continueWith Trace.more "
    "Trace.readHidden Trace.replay Trace.stock Trace.width acceptedCoin acceptedFile action "
    "actualSplit afterOne allBurns blockOrder blocked cannotRepeat changes coinFunds coinReplay "
    "combined compose consumed dataFee eachPrefix effect emptyTrace ending equalHeight "
    "everyBatch exactlyOnce fileFunds fileOrder firstBlocks fitStable forkDifference formed "
    "fromOrigin fromVerified gasAndFees headerBase headerReceipt itemOrder lastBlock later "
    "nextAvailable nextKeeps nilRead noHiddenRemainder noNewFileSpend noPartialBlock noWrap "
    "nonceBatch nonceHistory nonceOne nothing ordered orderedOnce origin packet paidCoin "
    "paidFile paidFrame paidThrough posted postsAppend prefixEffect priceFits priceRead "
    "projected purpose readAll readSound readSupply receiptAt receiptTotals recorded "
    "referenceExact releaseOrRevoke releasedExactly removed sameBounds sameHeader sameOpening "
    "sameStart sequenceBills sequenceKeeps settled singleKeeps spent stopped storedOrder "
    "strictQuote supplyTotal taken totals transition unchangedAfterReward usedRefused"
).split()}


def prerequisites(work):
    # Use only the direct sibling built by this invocation of --settlement.
    # Compare the entire imported source closure and each build timestamp.
    checked = work.parent / "privatesettlement"
    originals = previous["settlement"]["closure"]()
    for folder, names in (("bundle", "Schedule Window Fees Match"), ("quotes", "NextPrice Agreement"),
                          ("privatesettlement", "NoteStock NoteDelta NoteSeries PrivateJob PrivateAcceptance "
                           "PrivateTrace PrivateSupply PrivateOpening PrivateBranch PrivateAmounts PrivateEntries")):
        for name in names.split():
            require(name not in originals, "Duplicate prerequisite " + name)
            originals[name] = HERE.parent / folder / (name + ".lean")
    for name, source in originals.items():
        src = checked / source.name
        obj = checked / (name + ".olean")
        require(src.read_bytes() == source.read_bytes(), "Changed checked source " + name)
        require(obj.is_file() and src.stat().st_mtime_ns <= obj.stat().st_mtime_ns,
                "Missing or stale object " + name)
        require(name not in MODULES, "Module collision " + name)
        shutil.copyfile(src, work / src.name)
        shutil.copyfile(obj, work / obj.name)


def check(work):
    require(work != HERE and not list(work.glob("*.olean")), "Use a fresh data settlement directory")
    require({p.stem for p in HERE.glob("*.lean")} == set(MODULES), "Review data settlement modules")
    prerequisites(work)
    results = set()
    for name in MODULES:
        source = HERE / (name + ".lean")
        dest = work / source.name
        if name == "MixedEvents":
            require(dest.read_bytes() == source.read_bytes(), "Changed mixed block observations")
        else:
            shutil.copyfile(source, dest)
        results.update(compile_module(work, name))
    require(results == REQUIRED, f"Review mixed settlement results {sorted(results ^ REQUIRED)}")
    controls = (work / "MixedControls.lean").read_text().splitlines()
    examples = [line for line in controls if line.startswith("example :")]
    rejected = [line for line in examples if line.startswith("example : ¬")]
    require(len(examples) == 43 and len(rejected) == 36 and
            all(line.endswith("by decide +kernel") for line in examples), "Review control examples")
    print(f"Checked {len(results)} mixed settlement results and rejected {len(rejected)} false claims.")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
