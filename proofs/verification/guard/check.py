"""Kernel checks for Guard execution and real node output."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "Program Runtime Assembly Machine Execute Dispatch Clocks Pay Cancel Deadline Branches Native "
    "Settlement Closure Wallet Cases"
).split()
REQUIRED = {"Ghost.Guard." + name for name in (
    "runtimeExact pushFits destinations exactlyTwoPaths distinctEnds paysIff recommitsIff "
    "exclusive oneWrite bothFloors outsideAction noteOffset noteLength identifyAction "
    "settlementRequest recommitRequest cancelPath exactBoundary successfulAction tooSoon "
    "needsAction slotRequest overflowHeight checkHeight overflowTime checkTime checkRecipient "
    "noLaterUse payCloses cancelCloses floorExact releaseExact floorsInWords emptyRevert "
    "zeroBit boolAnd andZero firstJump secondJump dispatch readsMarker payDestination "
    "readsAction recommitDestination payRequest continueOn zeroTest lowTest addressTest "
    "releasePath retainedRelease debitExact noEmptyRecommit retainedCancel walletFloor "
    "cannotTruncate blocksAlone secondsAlone noDirtyDestination noExtraBytes "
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
    (bad / "Early.lean").write_text(
        "import Cases\nopen Ghost.Guard\n"
        "example : (run (exampleCall false false 8740 260199)).isSome = true := by decide\n")
    bridge["must_reject"](bad, "Early.lean", "a payout one second before the hold expires")
    (bad / "NoAction.lean").write_text(
        "import Cases\nopen Ghost.Guard\n"
        "example : (run (exampleCall true false 8740 260200)).isSome = true := by decide\n")
    bridge["must_reject"](bad, "NoAction.lean", "a cancellation outside an action")
    print(f"Checked {len(seen)} Guard results against the selected node.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
