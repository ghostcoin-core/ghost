"""Check the coin stock, posted settlement, rollback and readback after blocksettlement."""

from pathlib import Path
import runpy
import shutil
import sys


HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE.parent / "bindingflow/check.py"))
settlement = prior["settlement"]
compile_module, require = prior["compile_module"], prior["require"]
MODULES = (
    "NoteStock NoteDelta NoteSeries PrivateJob PrivateAcceptance PrivateTrace PrivateSupply "
    "PrivateOpening PrivateBranch PrivateAmounts PrivateEntries PrivateReadback PrivateEvents "
    "PrivateChecks PrivateEvidence PrivateControls"
).split()

REQUIRED = {"Ghost.PrivateSettlement." + n for n in (
    "Agrees.hidden Bounded.next Bounded.reference Bounded.series Sample.branchBalances "
    "Sample.branchMarkers Sample.distinct Sample.exactReadback Sample.headsAfterReopen "
    "Sample.oldBranch Sample.oldState Sample.priorChecked Sample.replaced Sample.selectedBranch "
    "Sample.selectedChecked Sample.selectedMoney Sample.selectedState Sample.switched Trace.append "
    "Trace.bounds Trace.funds Trace.replay Trace.sound Trace.stock Trace.storedSupply "
    "Trace.wordBalance acceptedByNode acceptedPrice admitted allBurns allRead alternative appended "
    "boundedCommit boundedInput boundedQuote coinBudget commitAction complete concatenate countAdd "
    "coversGas emptyTrace ending equalHeight everyBlock executed extend feeAgreement feeSplit "
    "firstReads forward fromOrigin fromVerified header inRange join markOne markerAppend "
    "markerOrder markerUnique movements noUnfundedPayout oneMore ordered originBounds "
    "programAppend quoteFits readCorrect readStock recognized recorded retainedMarkers sameInput "
    "sameOpeningRefused singleSpend split stopped stored unavailable "
).split()}
REQUIRED |= {"Ghost.NoteStock." + n for n in (
    "absent accepted account compose consumesInput covered cut ends everyPrefix exactBalance "
    "extracted failureStops liveUnique markerTaken missing noReplay noReuse origin persists "
    "preserves recorded separated singleUse sizes soundDeposit soundReplace step usedUnique valid "
).split()}


def prerequisites(work):
    # The standalone settlement job always reconstructs these modules in
    # the same fresh workspace. Confirm the source for every reused object.
    previous = work.parent / "blocksettlement"
    for name, source in settlement["closure"]().items():
        src = previous / source.name
        require(src.read_bytes() == source.read_bytes(), "Different checked source " + name)
        shutil.copyfile(src, work / source.name)
        shutil.copyfile(previous / (name + ".olean"), work / (name + ".olean"))
    for parent, modules in (("bundle", "Schedule Window Fees Match"), ("quotes", "NextPrice Agreement")):
        for name in modules.split():
            src = HERE.parent / parent / (name + ".lean")
            require(not (work / src.name).exists(), "Module collision " + name)
            shutil.copyfile(src, work / src.name)
            compile_module(work, name)


def check(work):
    require(work != HERE and not list(work.glob("*.olean")), "Use a fresh private settlement directory")
    require({p.stem for p in HERE.glob("*.lean")} == set(MODULES), "Review private settlement modules")
    prerequisites(work)
    seen = set()
    for name in MODULES:
        src = HERE / (name + ".lean")
        dest = work / src.name
        if name == "PrivateEvents":
            require(dest.read_bytes() == src.read_bytes(), "Different reopened branch observations")
        else:
            shutil.copyfile(src, dest)
        seen.update(compile_module(work, name))
    require(seen == REQUIRED, f"Review private settlement results {sorted(seen ^ REQUIRED)}")
    controls = (work / "PrivateControls.lean").read_text().splitlines()
    rejected = [line for line in controls if line.startswith("example : ¬")]
    require(len(rejected) == 43 and all(line.endswith("by decide +kernel") for line in rejected),
            "Review false-claim inventory")
    print(f"Checked {len(seen)} private settlement results and {len(rejected)} false claims.")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
