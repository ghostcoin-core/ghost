"""Kernel checks for browser commit authorization."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "Caps CommitCost CheckPayment Submission SubmissionRows ApprovalExamples "
).split()
REQUIRED = {"Ghost.Approval." + name for name in (
    "limits tipBound gasRange priced machineBounds totalAtMost afterDebit noExcess threshold "
    "fullSize exactBalance exactPayment acceptedPayment authentic honest equalFields changedRequest "
    "usesOne atMostOne permitted onlySigned costBound walletRequired refuseChanged checkedAtSend "
    "lostReply inconsistentReply replyIndependent observed atLimit extraUnit fullNonce paidExample "
    "uncertainExample refusedExample "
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
    (bad / "UnboundedTip.lean").write_text(
        "import ApprovalExamples\nopen Ghost.Approval\n"
        "example : tip boundary = 2000000001 := by decide\n")
    bridge["must_reject"](bad, "UnboundedTip.lean", "a higher tip")
    (bad / "OneGas.lean").write_text(
        "import ApprovalExamples\nopen Ghost.Approval\n"
        "example : Allowed {boundary with estimate := 436745} := by decide\n")
    bridge["must_reject"](bad, "OneGas.lean", "one gas above the estimate limit")
    (bad / "ShortBalance.lean").write_text(
        "import ApprovalExamples\nopen Ghost.Approval\n"
        "example : Allowed {boundary with balance := boundary.balance-1} := by decide\n")
    bridge["must_reject"](bad, "ShortBalance.lean", "one unit too little")
    (bad / "Cancelled.lean").write_text(
        "import ApprovalExamples\nopen Ghost.Approval\n"
        "example : (replay .cancelSend boundary).submissions.length = 1 := by decide\n")
    bridge["must_reject"](bad, "Cancelled.lean", "submission after cancellation")
    (bad / "Changed.lean").write_text(
        "import ApprovalExamples\nopen Ghost.Approval\n"
        "example : (replay .wrongCheck boundary).waitForReceipt = true := by decide\n")
    bridge["must_reject"](bad, "Changed.lean", "trusting a different transaction hash")
    (bad / "Duplicate.lean").write_text(
        "import ApprovalExamples\nopen Ghost.Approval\n"
        "example : (replay .lookupFail boundary).submissions.length = 2 := by decide\n")
    bridge["must_reject"](bad, "Duplicate.lean", "a second send after a lost reply")
    print(f"Checked {len(seen)} commit approval results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
