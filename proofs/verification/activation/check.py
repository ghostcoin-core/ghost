"""Kernel checks for activation boundaries and the public test profile."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
REQUIRED = {"Ghost.Activation." + name for name in (
    "startUnset missingHead blockBoundary blockWindow ordinaryPersists firstActive "
    "timeBoundary sunsetBoundary sunsetUnset clocksAgree upgradePrefix scheduleAgreement "
    "compiledSchedule differential scheduleShape noDelayedSwitch replayStable "
    "profileCoverage forbiddenNeverEnabled"
).split()}


def main(work):
    seen = set()
    for name in ("ActivationRows", "Schedule", "Profile"):
        path = work / f"{name}.lean"
        source = HERE / path.name
        if name != "ActivationRows":
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"Review {name} against the node")
        result = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                               work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](result, name))
    require(seen == REQUIRED, f"Changed activation results {sorted(seen ^ REQUIRED)}")
    for name, claim in [
        ("Early", "blockOn false none (some 12) (some 11) = true"),
        ("Late", "blockOn false none (some 12) (some 12) = false"),
        ("AfterStop", "blockOn true (some 15) (some 12) (some 15) = true"),
        ("NoHead", "timeOn (some 0) none = true"),
        ("NoSunset", "rescueOff none (2^64 - 1) = true"),
        ("Withdrawals", "covered \"GetEIP4895TransitionTime\" = false"),
    ]:
        test = f"Reject{name}.lean"
        (work / test).write_text(
            f"import Profile\nopen Ghost.Activation\nexample : {claim} := by decide\n")
        bridge["must_reject"](work, test, claim)
    print(f"Checked {len(seen)} activation results against the selected node.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
