"""Kernel checks for whole-ledger accounting and real node output."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
POSTINGS = (
    "MarkerStep ExecutionStep Journal Execution OpeningLayout FieldLaw RevealEquations "
    "Conservation SpendOnce Opening NodeWire Wire Retained Accounting Leaf Membership "
    "Interval Index Identity Holding Content Isolation Change Calls CallHistory Notices Funds "
    "Money Receipt Postings Settled Solvent Reconcile Books"
).split()
MODULES = (
    "Combined Ordinary Slots Charges Moves Blocks SupplyEquation RetainedRows GenesisSupply "
    "LaunchRule LaunchSteps LaunchSupply NodeRows Examples"
).split()
REQUIRED = {"Ghost.Supply." + name for name in (
    "heightBound creditOnce noOverflow completeSupply policyCharge publicCharge fundReserve "
    "Unchanged.safe Unchanged.trans fromNothing spendable accountWord distinct initialCap "
    "deposited lockFunds partialPayment chargedOnce retainedReturn retainedClose "
    "compareAfterRollback oneMove sequenceCovered combineSteps valuesStart valuesEnd "
    "ordinaryBatch newSlot distributed fromSlot retainedEquation sameHeight sameLoss noExcess "
    "oneBalance noDoubleCount testProfile noInitialAccount noInitialStock testGenesisEmpty "
    "onlyScheduledSupply accountBoundFromGenesis replacementFromGenesis firstBlockFromGenesis "
    "scanSound scanComplete firstConfirmed confirmedSelected shallowStable cannotSkip "
    "leaderExactly heaviestAgree tieRefused genesisClock launchProfile launchEmpty "
    "launchNoAllocation launchIssuance launchAccountBound launchExample launchNotEarly "
    "unscheduled launchRequiresEvidence historicalAgreement sampleMedians sampleBoundaries "
    "medianKnown thresholdRank medianThreshold medianMatchesExactly leaderExists addLeader "
    "continueLeaders scanLeaders anchorCriterion sameLeaders tipOrder lowerWorkIgnored "
    "publicFirst knownAnchorRefused lateReleaseRefused sameStart"
).split()}


def main(work):
    seen = set()
    for name in POSTINGS + MODULES:
        path = work / f"{name}.lean"
        source = (HERE.parent if name in POSTINGS else HERE) / path.name
        if not path.exists():
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"{name} differs from the node")
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", path.name], work,
                     LEAN_PATH=str(work))
        checked = bridge["check_axioms"](output, name)
        if name in MODULES:
            seen.update(checked)
    require(REQUIRED == seen, f"Changed kernel results {sorted(REQUIRED ^ seen)}")
    bad = work / "negative"
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    (bad / "Refund.lean").write_text(
        "import Examples\nopen Ghost.Supply\n"
        "example : returned.retired = 0 := by decide\n")
    bridge["must_reject"](bad, "Refund.lean", "refunding the retired part of an action fee")
    (bad / "CountTwice.lean").write_text(
        "import Examples\nopen Ghost.Supply\n"
        "example : circulating holders opened = circulating holders blockOne + 1000 := by decide\n")
    bridge["must_reject"](bad, "CountTwice.lean", "counting locked funds twice")
    for name, claim in [
        ("Premine", "testBalances 0 = 1"),
        ("InitialEscrow", "Observed.genesisTotals.2.2 = 1"),
        ("GenesisSubsidy", "Observed.testSchedule.2.2.2 > 0"),
    ]:
        (bad / f"{name}.lean").write_text(
            f"import GenesisSupply\nopen Ghost.Supply\nexample : {claim} := by decide\n")
        bridge["must_reject"](bad, f"{name}.lean", claim)
    bridge["reject_examples"](bad, "import LaunchSupply\nopen Ghost.Supply\n", [
        ("LaunchGrant", "launchBalances 0 > 0", "a launch grant"),
        ("LaunchPrivate", "Observed.launchTotals.1 > 0", "a funded private pool at launch"),
        ("WrongAnchor", "sampleBlock.height = 971727", "a later Bitcoin block"),
        ("FiveBlocks", "(selectAnchor Observed.sampleTime sampleHeaders.dropLast).isSome",
         "five confirmations"),
        ("NoParent", "(selectAnchor Observed.sampleTime (sampleHeaders.drop 4)).isSome",
         "selection without the previous median"),
        ("ShortMedian", "medianMatches (List.replicate 10 8) (some 8) = true",
         "a median with ten timestamps"),
        ("FiveHigh", "medianMatches (List.replicate 5 9 ++ List.replicate 6 8) (some 9) = true",
         "a threshold reached by only five of eleven timestamps"),
        ("DropTie", "(([⟨3, sampleHeaders⟩, ⟨3, sampleHeaders.dropLast⟩] : List BitcoinTip)"
         ".foldl addTip []).length = 1", "dropping a greatest-work tie"),
        ("WrongTip", "(([⟨3, []⟩, ⟨1, sampleHeaders⟩] : List BitcoinTip)"
         ".foldl addTip []).map BitcoinTip.work = [1]", "choosing the last, lower-work branch"),
        ("ShortPrefix", "(16, 971723) ∈ acceptedPrefixes 1792159653",
         "accepting the first historical crossing a block too early"),
        ("KnownBlock", "(publicLaunch 1 1 Observed.sampleTime Observed.sampleTimestamp false "
         "[⟨1, sampleHeaders⟩]).isSome", "a block known before the public release"),
        ("LateSource", "(publicLaunch Observed.sampleTime 1 Observed.sampleTime "
         "Observed.sampleTimestamp true [⟨1, sampleHeaders⟩]).isSome", "source first published at cutoff"),
        ("LateAnnouncement", "(publicLaunch 1 (Observed.sampleTime+1) Observed.sampleTime "
         "Observed.sampleTimestamp true [⟨1, sampleHeaders⟩]).isSome", "a late announcement"),
        ("Premature", "(launchSelection Observed.frozenTime Observed.sampleTimestamp true "
         "[⟨1, sampleHeaders⟩]).isSome", "activation with an unset time"),
        ("Disagreement", "(chooseAnchor Observed.sampleTime "
         "[⟨1, sampleHeaders⟩, ⟨1, sampleHeaders.dropLast⟩]).isSome", "a disputed tie"),
    ])
    print(f"Checked {len(seen)} supply and launch results against the selected node.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
