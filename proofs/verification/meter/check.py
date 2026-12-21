"""Kernel checks for the frozen Guard gas budget."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "NativeCosts Forward CostTrace ActualCalls MaxRate "
).split()
REQUIRED = {"Ghost.Meter." + name for name in (
    "exactCap exactCall ceiling maximum oneMore tight least monotone afterRefund noWrap retained "
    "lowerBound sufficient exactRun unique refund minimum joinExpense joinNeed actualCancel "
    "actualRelease splitCosts totals fitsClose unspent cancelRate payRate anyRecommit anyRelease "
    "actual startingGas components candidate lastRate priceRange "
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
    (bad / "Lost.lean").write_text(
        "import MaxRate\nopen Ghost.Meter\n"
        "example : cap 64 = 64 := by decide\n")
    bridge["must_reject"](bad, "Lost.lean", "forwarding a whole sixty-fourth")
    (bad / "Round.lean").write_text(
        "import MaxRate\nopen Ghost.Meter\n"
        "example : required 63 = 64 := by decide\n")
    bridge["must_reject"](bad, "Round.lean", "rounding the last sub-64 amount upward")
    (bad / "Need.lean").write_text(
        "import MaxRate\nopen Ghost.Meter\n"
        "example : need (priced release) = 75997 := by decide\n")
    bridge["must_reject"](bad, "Need.lean", "using only net expense as the initial budget")
    (bad / "Late.lean").write_text(
        "import MaxRate\nopen Ghost.Meter\n"
        "example : need (priced cancel) = 35153 := by decide\n")
    bridge["must_reject"](bad, "Late.lean", "starting one gas below the cancellation requirement")
    (bad / "Wrong.lean").write_text(
        "import MaxRate\nopen Ghost.Meter\n"
        "example : expense (close beforeCancel estimate) = 250000 := by decide\n")
    bridge["must_reject"](bad, "Wrong.lean", "using all of the proposed action budget")
    (bad / "Last.lean").write_text(
        "import MaxRate\nopen Ghost.Meter\n"
        "example : limit allowance (expense beforeCancel) = 242490 := by decide\n")
    bridge["must_reject"](bad, "Last.lean", "forwarding one gas past the checked boundary")
    (bad / "Log.lean").write_text(
        "import MaxRate\nopen Ghost.Meter\n"
        "example : estimate = recommit + appendCost := by decide\n")
    bridge["must_reject"](bad, "Log.lean", "omitting the closing logs")
    (bad / "Transfer.lean").write_text(
        "import MaxRate\nopen Ghost.Meter\n"
        "example : limit allowance (expense beforePay) = 242489 := by decide\n")
    bridge["must_reject"](bad, "Transfer.lean", "confusing the two successful paths")
    print(f"Checked {len(seen)} Guard gas results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
