"""Kernel checks for the reveal retry policy."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "RetryLimits PinnedInput SelectedPayment RetryStep RetryHistory RetryRows RetryCases "
).split()
REQUIRED = {"Ghost.Retry." + name for name in (
    "sameIff keepExactly canPrepare pinned oneLocator neverPaysChange cannotMove hasAttempt "
    "restricted selectedOnce selectedCost enabled expiredPin nextValid progress nonempty bounds "
    "first repeatGuard acceptedReceipt errorFinal resetCounter outputOne outputShape increases bound "
    "properties ordered samePosition limited expired finalReceipt replayed lastAttempt noChange "
    "noBroadcast newWindow noAutomaticRetry "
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
    (bad / "NewCoin.lean").write_text(
        "import RetryCases\nopen Ghost.Retry\n"
        "example : sent .change = [0,1] := by decide\n")
    bridge["must_reject"](bad, "NewCoin.lean", "paying the same request from its change")
    (bad / "ExtraFee.lean").write_text(
        "import RetryCases\nopen Ghost.Retry\n"
        "example : sent .lastFee = [0,1,2,3] := by decide\n")
    bridge["must_reject"](bad, "ExtraFee.lean", "a fourth fee attempt")
    (bad / "ObsoletePin.lean").write_text(
        "import RetryCases\nopen Ghost.Retry\n"
        "example : sent .oldPin = [0] := by decide\n")
    bridge["must_reject"](bad, "ObsoletePin.lean", "broadcast from an expired checkpoint")
    (bad / "Resend.lean").write_text(
        "import RetryCases\nopen Ghost.Retry\n"
        "example : sent .newProof = [0,0,0,0,0,0] := by decide\n")
    bridge["must_reject"](bad, "Resend.lean", "a sixth send with the same proof")
    (bad / "TooMuch.lean").write_text(
        "import RetryCases\nopen Ghost.Retry\n"
        "example : sent .tooMuch = [0] := by decide\n")
    bridge["must_reject"](bad, "TooMuch.lean", "spending more than the selected coin")
    (bad / "TimedOut.lean").write_text(
        "import RetryCases\nopen Ghost.Retry\n"
        "example : sent .timeout = [0,0] := by decide\n")
    bridge["must_reject"](bad, "TimedOut.lean", "another resend after the time budget")
    print(f"Checked {len(seen)} reveal retry results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
