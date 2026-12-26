"""Kernel-check complete-list confirmation and its selected-branch bridge."""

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
    "BranchLink PositionList PairedLists EvidenceBounds TypedEffect RevealAgreement FundingAgreement "
    "SelectedHeader ConfirmedAction FullHeader ConfirmationFrame ObservedConfirmation "
    "ConfirmationInputs ConfirmationExamples"
).split()
REQUIRED = {"Ghost.Confirmation." + name for name in (
    "fitsIff shapeIff neverTwice positionIff singleton uniqueIff oneIndex "
    "passIff needIff thenIff onlyIff atIff pairIff samePosition duplicateRefused sentBytes sameRoots "
    "allowedIff bodyFirst rootOrder completeLists countAll logIff effectIff extraRefused typedFirst "
    "remainderIff coinIff dataIff coinFields dataFieldsExact revealIff "
    "fundingIff targetIff compareCommitIff commitIff routeValues "
    "includedIff inclusionEvidence depthIff settledIff parentOnly displaced wrongNetwork heldIff "
    "depthBridge settlementBridge countBridge replaced tooShallow orphanError pendingIff fundedIff trackedPayment "
    "settledPayment settledCommit uniqueConfirmation localIff coinActionIff noSideHeader pinnedAboveGenesis "
    "fullOnBranch lostFullConfirmation segmentExact wireWidths revealFields coinNote decisionBytes "
    "commitBytes layout compiledCases firstInclusion compiledRechecks compiledLimits"
).split()}

FALSE_CLAIMS = (
    ("ExtraItem", "shape 4097 4097 = true", "a 4,097th transaction"),
    ("DifferentCounts", "shape 3 2 = true", "an incomplete receipt list"),
    ("SharedBytes", "allowance 1 1 1 67108865 = true", "borrowing the transaction budget for receipts"),
    ("EmptyBytes", "fits 8 [⟨1,0,80⟩] = true", "a captured empty transaction"),
    ("RootOrder", "trial 0 1 39 = [5,0,5]", "checking receipts first when both roots differ"),
    ("Duplicate", "trial 0 1 8 = [0,2,0]", "accepting the same transaction twice"),
    ("WrongPosition", "trial 0 1 9 = [0,2,0]", "a successful receipt at a different position"),
    ("Failure", "trial 0 1 10 = [0,2,0]", "an unsuccessful receipt"),
    ("ExtraLog", "trial 0 1 15 = [0,2,0]", "ignoring an extra log from another account"),
    ("Recipient", "trial 0 1 26 = [0,2,0]", "a different reveal recipient"),
    ("BadPurpose", "trial 1 2 28 = [0,3,9]", "a purpose other than release or revocation"),
    ("ChangedNote", "trial 3 1 22 = [0,2,0]", "a changed commitment note"),
    ("Sender", "trial 3 0 41 = [0,1,0]", "funding with a different signed sender"),
    ("Reserve", "trial 4 0 46 = [0,1,9]", "a data commit with the wrong reserve"),
    ("Side", "trial 0 1 33 = [0,2,0]", "a displaced block still held in memory"),
    ("Genesis", "trial 0 1 34 = [0,2,0]", "a known but different genesis"),
    ("Shallow", "recheck 1 5 [40,41] none = [1,6,1,40,0,1,1]", "settling with only one block above"),
    ("Parent", "recheck 1 6 [41,42,43] (some 40) = [1,8,0,40,0,3,1]",
     "a parent hash without a full header"),
    ("Replaced", "recheck 1 4 [39,55,56,57] none = [1,7,1,55,0,2,1]",
     "retaining settlement at the same height on a different branch"),
    ("Network", "recheck 2 5 [40,41,42] none = [2,7,1,40,0,2,1]", "moving inclusion to another network"),
)


def main(work):
    for name, source in projection["pinned"]().items():
        require((work / name).read_text() == source, f"Changed Rust projection in {name}")
    require((work / "BranchLink.lean").read_text() == projection["shared"](), "Changed branch proof")
    require(sha256((work / "ObservedConfirmation.lean").read_bytes()).hexdigest() == projection["OBSERVED"],
            "Changed confirmation cases")
    bad = work / "negative"
    bad.mkdir()
    seen = set()
    for module in MODULES:
        dest = work / f"{module}.lean"
        if module not in ("BranchLink", "ObservedConfirmation"):
            shutil.copyfile(HERE / dest.name, dest)
        obj = module + ".olean"
        output = bridge["run"]([*bridge["LEAN"], "-o", obj, dest.name], work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, module))
        shutil.copyfile(work / obj, bad / obj)
    require(seen == REQUIRED, f"Changed confirmation results {sorted(seen ^ REQUIRED)}")
    bridge["reject_examples"](bad, "import ConfirmationExamples\n"
                              "open Ghost.Confirmation Ghost.Confirmation.Fixture\n", FALSE_CLAIMS)
    print(f"Checked {len(seen)} confirmation results and rejected {len(FALSE_CLAIMS)} false claims.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
