"""Kernel checks for a payment on the selected branch."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "PaymentBatch BatchRows BatchCases CheckedPages "
    "CurrentBlock ConfirmHistory DisplayPayment HintWindow DisplayRows DisplayCases "
).split()
REQUIRED = {"Ghost.Display." + name for name in (
    "checkedSlice kept renewed lostView sources selected stable moved retired fork shortened missing noEvidence "
    "beforeStart joined keeps heldThrough origin afterLoss newProof afterDisagreement "
    "afterReplacement grounded backed inclusion success retained paidOnce positionAndSize "
    "exactWindow width limited inRange newestFirst unique hit absent allRows replacement declined "
    "oldBranchBack exactReplyIds orderedCost evidenceBudget continueReading batchReader "
).split()}


def main(work):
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
    (bad / "OldSalt.lean").write_text(
        "import CheckedPages\nopen Ghost.Display\n"
        "example : matchesReceipts [⟨0,0,[1],[2],some [3]⟩] [⟨0,0,[1],[2],none⟩] = true := by decide\n")
    bridge["must_reject"](bad, "OldSalt.lean", "reusing an old salt for a matching leaf")
    (bad / "Stale.lean").write_text(
        "import DisplayCases\nopen Ghost.Display\n"
        "example : recheck (some first) (movedHint false) = some first := by decide\n")
    bridge["must_reject"](bad, "Stale.lean", "keeping an old success on a new branch")
    (bad / "HintAlone.lean").write_text(
        "import DisplayCases\nopen Ghost.Display\n"
        "example : recheck none (movedHint false) = some later := by decide\n")
    bridge["must_reject"](bad, "HintAlone.lean", "completing from a hint alone")
    (bad / "NoView.lean").write_text(
        "import DisplayCases\nopen Ghost.Display\n"
        "example : recheck (some first) ⟨none,some later,true⟩ = some later := by decide\n")
    bridge["must_reject"](bad, "NoView.lean", "displaying success after losing agreement")
    (bad / "Unconfirmed.lean").write_text(
        "import DisplayCases\nopen Ghost.Display\n"
        "example : recheck none ⟨some reorg,some first,true⟩ = some first := by decide\n")
    bridge["must_reject"](bad, "Unconfirmed.lean", "using a different block at the same height")
    (bad / "TooMany.lean").write_text(
        "import DisplayCases\nopen Ghost.Display\n"
        "example : (candidates (branch (2^48) 1)).length = 17 := by decide\n")
    bridge["must_reject"](bad, "TooMany.lean", "a seventeenth fallback block")
    (bad / "Back.lean").write_text(
        "import DisplayCases\nopen Ghost.Display\n"
        "example : observe (some first) [movedHint false,⟨some (branch 100 60),none,false⟩] = some first := by decide\n")
    bridge["must_reject"](bad, "Back.lean", "reviving an old confirmation without evidence")
    (bad / "Duplicate.lean").write_text(
        "import PaymentBatch\nopen Ghost.Display\n"
        "example : fitsBatch 1 3 [1,2,2] = true := by decide\n")
    bridge["must_reject"](bad, "Duplicate.lean", "a repeated reply for a missing slot")
    (bad / "ResetBudget.lean").write_text(
        "import PaymentBatch\nopen Ghost.Display\n"
        "example : payBytes 8 ([3,4] ++ [3]) = some 5 := by decide\n")
    bridge["must_reject"](bad, "ResetBudget.lean", "starting the byte budget again mid-block")
    print(f"Checked {len(seen)} payment confirmation results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
