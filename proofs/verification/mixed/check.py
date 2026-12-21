"""Kernel checks for all retained marker charges and action debits."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "MixedMarks BundleCharges MixedSteps UnifiedUse OneLock MixedRows MixedCases MixedExample "
).split()
REQUIRED = {"Ghost.Mixed." + name for name in (
    "routeTable followed append idle unrelated charged budget noSecond excluded bodies accepted "
    "discarded rollbackFatal rollbackShort skipState bundleMarks splitPart both singleton "
    "concatenate occupied markerAndNonce markerAndDebit byRoute oneCoin oneData oneEach laterBlocked "
    "cannotReplay failedAction makeLock lockPresent noOtherCharge noPriorCharge preciseCounter "
    "noReloadReplay uniqueLock recordedPairs originalAndReplacement returnedAndReverted paidBundle "
    "structuralLoss reprice fundedLock keptDebit concreteReplayRefused bundledCharge concreteBundle "
).split()}


def main(work):
    for name in ("MarkerStep", "SpendOnce"):
        source = HERE.parent / f"{name}.lean"
        shutil.copyfile(source, work / source.name)
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", source.name], work,
                     LEAN_PATH=str(work))
        bridge["check_axioms"](output, name)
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
    (bad / "Ordinary.lean").write_text(
        "import MixedExample\nopen Ghost.Mixed\n"
        "example : (race .bundled .ordinary).2.length = 2 := by decide\n")
    bridge["must_reject"](bad, "Ordinary.lean", "ordinary reuse of a bundled coin")
    (bad / "Policy.lean").write_text(
        "import MixedExample\nopen Ghost.Mixed\n"
        "example : (race .policy .bundled).2.length = 2 := by decide\n")
    bridge["must_reject"](bad, "Policy.lean", "a bundled spend after a policy lock")
    (bad / "Data.lean").write_text(
        "import MixedExample\nopen Ghost.Mixed\n"
        "example : (race .revoke .release).2.length = 2 := by decide\n")
    bridge["must_reject"](bad, "Data.lean", "release after a retained revocation")
    (bad / "Nonce.lean").write_text(
        "import MixedExample\nopen Ghost.Mixed\n"
        "example : spent.escrow.nonce = 0 := by decide\n")
    bridge["must_reject"](bad, "Nonce.lean", "restoring the action counter after a reverted call")
    (bad / "Debit.lean").write_text(
        "import MixedExample\nopen Ghost.Mixed\n"
        "example : spent.escrow.remaining = opened.escrow.remaining := by decide\n")
    bridge["must_reject"](bad, "Debit.lean", "undoing a retained action debit")
    (bad / "BadBundle.lean").write_text(
        "import MixedExample\nopen Ghost.Mixed\n"
        "example : (project false 0 ⟨fun _ => 0,0⟩ [.success oneBody,.fatal]).2 = demo 17 := by decide\n")
    bridge["must_reject"](bad, "BadBundle.lean", "keeping a charge from a structurally refused bundle")
    (bad / "Skipped.lean").write_text(
        "import MixedExample\nopen Ghost.Mixed\n"
        "example : (project false 0 ⟨fun _ => 0,0⟩ [.skip oneBody.post]).2 = demo 17 := by decide\n")
    bridge["must_reject"](bad, "Skipped.lean", "charging a skipped entry")
    print(f"Checked {len(seen)} mixed execution results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
