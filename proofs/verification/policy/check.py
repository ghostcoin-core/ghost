"""Kernel checks for escrow transitions and real node output."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "Slot Projected Invariant Transition History Storage Balance Action Ledger Population Recorded RecordedCases"
).split()
REQUIRED = {"Ghost.Escrow." + name for name in (
    "feesExact actionTrace failedCall actionReplay exhaustedByFee discardedAction concatenate "
    "survives unchangedOwner measured completeHistory noOverdraw staysClosed increments "
    "nonceRange noncesUnique alreadyCharged opened accounting movingNonce moveKeeps moveFits "
    "validSettle preserved closedNoAction individualBounds noWrap follows boundsHeld "
    "otherSlots reposted reconciled balanceSheet noCreation reservePart fullBacking "
    "reserveSufficient conserved allSlots emptyBooks fromZero remember neverFresh exampleStart "
    "exampleCharge examplePaths exampleRollback exampleClose exampleLedger exampleValue "
    "largestAmount withinWords neverAbsent readBack injective closedDurable cannotReopen "
    "resumed replayRefused requestSplit effects stateAfter exhausted staleDebit nonceCeiling "
    "zeroDebit sameBalance balanceAfter "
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
    require(REQUIRED <= seen, f"Missing kernel results {sorted(REQUIRED - seen)}")
    # A changed word must invalidate the comparison with recorded node state.
    bad = work / "negative"
    bad.mkdir(exist_ok=True)
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    (bad / "LostDebit.lean").write_text(
        "import Recorded\nopen Ghost.Escrow Ghost.Escrow.Observed\n"
        "example : (decode settled).debits = (decode distributed).debits := by decide\n")
    bridge["must_reject"](bad, "LostDebit.lean", "a missing retained action debit")
    (bad / "WrongAmount.lean").write_text(
        "import Balance\nimport Recorded\nopen Ghost.Escrow Ghost.Escrow.Observed\n"
        "example : remainingWord settled.w1 = (decode settled).locked := by decide\n")
    bridge["must_reject"](bad, "WrongAmount.lean", "reading the original amount as the current balance")
    print(f"Checked {len(seen)} escrow results against the selected node.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
