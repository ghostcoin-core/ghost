"""Kernel checks for public confirmations."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "WebPolicy PublicWindow WorkThreshold WorkExpiry CheckpointKeys ReadSource PublicAgreement "
    "SelectedView ShowChecked ConfirmationCases "
).split()
REQUIRED = {"Ghost.Witness." + name for name in (
    "constants exactTime pastClock nearClock signedBound required accept positiveWork rate "
    "fullWindow staleStart staleTip firstEnough earlyThreshold rising elapsedGuard cannotRecover "
    "shiftWork shiftClock keyCount included keyOrder savedBelow epochFormula allKeys keySource "
    "knownDistance noEpochSearch webKeys readExact latest seen followExact observedExact "
    "sharedObservation boundedLead both noDuplicate disagreement faithful screenExact noStart "
    "localTip suffixLimit exactPinKeys readyExact checkedExact noReceiptAlone bothTimes "
    "staleDuringCheck actualInclusion sameHeight retired depthForUse browserTimes linkedExample "
    "acknowledged onlyDisplayed requireLinked differentSources laterExpiry tooFar limitedRetry "
    "networkRequired "
).split()}


def main(work):
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        source = HERE / path.name
        if not path.exists():
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"{name} differs from the checked policy source")
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", path.name], work,
                     LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, name))
    require(REQUIRED == seen, f"Changed kernel results {sorted(REQUIRED ^ seen)}")
    bad = work / "negative"
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    (bad / "OneVoice.lean").write_text(
        "import ConfirmationCases\nopen Ghost.Witness\n"
        "example : presents direct 1 true = true := by decide\n")
    bridge["must_reject"](bad, "OneVoice.lean", "one origin counting twice")
    (bad / "Cached.lean").write_text(
        "import ConfirmationCases\nopen Ghost.Witness\n"
        "example : presents ahead 30 true = true := by decide\n")
    bridge["must_reject"](bad, "Cached.lean", "using only the work threshold before proof checking")
    (bad / "BrokenLink.lean").write_text(
        "import ConfirmationCases\nopen Ghost.Witness\n"
        "example : presents moved 1 true = true := by decide\n")
    bridge["must_reject"](bad, "BrokenLink.lean", "a changed parent link during the final read")
    (bad / "Spending.lean").write_text(
        "import ConfirmationCases\nopen Ghost.Witness\n"
        "example : Ghost.Best.settled saved route chainId entry = some true := by decide\n")
    bridge["must_reject"](bad, "Spending.lean", "using one displayed confirmation as two blocks above")
    (bad / "Rate.lean").write_text(
        "import ConfirmationCases\nopen Ghost.Witness\n"
        "example : checkTipWork ⟨100000,130720,130720,16385,0,4190463⟩ = true := by decide\n")
    bridge["must_reject"](bad, "Rate.lean", "rounding the required recent work down")
    print(f"Checked {len(seen)} public confirmation results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
