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
    "SelectedView ShowChecked ConfirmationCases ConsistentHeads PreparedHeaders "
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
    "networkRequired exactExtension sameExtensions freshExtension checkedOverlap provisionalBound "
    "projectedReadings sameHandover earlyBound freshHandover "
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
    example = (
        "import ConfirmationCases\nimport ConsistentHeads\nopen Ghost.Witness\n"
        "def observedTime (n : Id) := 120 + n % 100 * 10\n"
        "def splitChild : Source := ⟨1,some chainId,some ⟨102,202,101,true⟩,none,none⟩\n"
        "def along : Pair := ⟨witness 1 102,ahead⟩\n"
        "def apart : Pair := ⟨splitChild,ahead⟩\n"
        "def result (a b : Pair) (t : Nat) := provisional saved route report entry a b "
        "observedTime 10 159 160 t 1 100 true\n"
        "example : result along along 160 = true := by decide\n"
        "example : agrees apart.left apart.right 101 101 = true := by decide\n")
    (bad / "Good.lean").write_text(example)
    run([*bridge["LEAN"], "Good.lean"], bad, LEAN_PATH=str(bad))
    for name, claim, reason in [
        ("FirstRead", "result apart along 160", "conflicting children before checking the proof"),
        ("FinalRead", "result along apart 160", "conflicting children after checking the proof"),
        ("Suspend", "result along along 130", "a suspended final observation"),
        ("IgnoredAge", "coherent [] [] observedTime 101 460 461", "an expired common tip"),
    ]:
        (bad / f"{name}.lean").write_text(example + f"example : {claim} = true := by decide\n")
        bridge["must_reject"](bad, f"{name}.lean", reason)
    prefix = (HERE / "PrepareCases.lean").read_text()
    (bad / "PrepareCases.lean").write_text(prefix)
    run([*bridge["LEAN"], "PrepareCases.lean"], bad, LEAN_PATH=str(bad))
    for name, claim, reason in [
        ("Excess", "warmCount 65 = 65", "preparing a sixty-fifth header"),
        ("NoRoom", "warmCount window > 0", "using the slot reserved for a new commit"),
        ("OldReading", "admitNow pair 129 160 160 = true", "reusing the observation from key backup"),
        ("ChangedTip", "admitNow ⟨direct,different⟩ 158 160 160 = true", "a conflicting current head"),
        ("NoPeer", "admitNow ⟨direct,direct⟩ 158 160 160 = true", "one source after a valid preparation"),
        ("LostWork", "admitNow pair 208 210 210 = true", "ignoring additional work required after backup"),
    ]:
        (bad / f"{name}.lean").write_text(prefix + f"\nexample : {claim} := by decide\n")
        bridge["must_reject"](bad, f"{name}.lean", reason)
    print(f"Checked {len(seen)} public confirmation results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
