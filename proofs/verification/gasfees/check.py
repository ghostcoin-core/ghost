"""Check public gas accounting and its connection to the retained ledger."""

import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
MODULES = (
    "GasTerms GasRules Prepayment Settlement RetainedGas PublicCall GasOutcome "
    "GasTrials GasObserved GasDifferential"
).split()
GENERATED = {"GasRules", "GasObserved"}
REQUIRED = {"Ghost.GasFees." + name for name in (
    "accepted noPurchase priceIdentity fullTip limitedTip exposure prepaidWithRoom buyExact "
    "intrinsicFailure intrinsicTaken invalidPool refundExact refundGreatest gasIdentity "
    "intrinsicBound gasWords poolIdentity receiptBudget exactFee prepaymentSplit refundAndFee "
    "monetaryWords noCounter exhausted reserveSafe settleAt retained creditWords "
    "keptBound callRetained tentativeWord chargesCovered balanceAt equalsPostings ledgerSteps "
    "failedCharge selfBeneficiary failedSelf circulating revertedGas exceptionalGas accountStep "
    "compiledReports observedInputs"
).split()}


def compile_module(work, name):
    output = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", f"{name}.lean"],
                           work, LEAN_PATH=str(work))
    return bridge["check_axioms"](output, name)


def ledger(work):
    # The integrated ledger check can reuse its already checked dependency
    # objects. A clean standalone run builds the same dependencies locally.
    if (work / "Moves.olean").is_file():
        return
    postings = runpy.run_path(str(HERE.parent / "chain/check.py"))["POSTINGS"]
    for directory, names in (
        ("", postings),
        ("policy", "Slot Projected Invariant Transition History Storage Action Ledger Population".split()),
        ("emission", "Recipe Rewards Bounds Rounding Monotone Halving Order Supply".split()),
        ("chain", "Combined Slots Charges Ordinary Moves".split()),
    ):
        for name in names:
            source = HERE.parent / directory / f"{name}.lean"
            shutil.copyfile(source, work / source.name)
            compile_module(work, name)


def drift(work):
    changed = work / "changed"
    extracted = (changed / "GasRules.lean").read_text()
    expected = (HERE / "GasRules.lean").read_text().replace("quotient : Nat := 5", "quotient : Nat := 2")
    require(extracted == expected, "Expected a change only in the active refund quotient")
    for name in ("GasTerms", "GasRules", "Prepayment"):
        if name != "GasRules":
            shutil.copyfile(HERE / f"{name}.lean", changed / f"{name}.lean")
        compile_module(changed, name)
    shutil.copyfile(HERE / "Settlement.lean", changed / "Settlement.lean")
    result = subprocess.run([*bridge["LEAN"], "Settlement.lean"], cwd=changed, text=True,
                            env={**os.environ, "LEAN_PATH": str(changed)},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    require(result.returncode == 1 and "omega could not prove" in result.stdout
            and "gross o u) / 2" in result.stdout and "gross o u) / 5" in result.stdout,
            "Expected the settlement proof to reject the old refund quotient.\n" + result.stdout)
    print("The settlement proof rejected the previous refund quotient.")


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected gas modules")
    ledger(work)
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        source = HERE / path.name
        if name not in GENERATED:
            shutil.copyfile(source, path)
        require(path.is_file() and path.read_bytes() == source.read_bytes(),
                f"Missing or changed gas module {name}")
        seen.update(compile_module(work, name))
    require(REQUIRED == seen, f"Changed gas results {sorted(REQUIRED ^ seen)}")
    drift(work)
    bad = work / "negative"
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    for name, claim in (
        ("Price", "price ⟨100,20,2,7,5⟩ = 20"),
        ("Exposure", "gate ⟨100,20,2,7,5⟩ 2004 500 = .ok"),
        ("Overflow", "gate ⟨2,2^255,0,1,0⟩ (2^256-1) 500 = .ok"),
        ("Priority", "effectiveTip offer = 8"),
        ("Refund", "refund offer usage = 30"),
        ("Used", "charged offer usage = gross offer usage"),
        ("Block", "returnGas offer usage (buy offer 3000 500).pool = 500"),
        ("Intrinsic", "(enter offer 3000 500 101).1.balance = 3000"),
        ("Revert", "(applied (initial 3000) 0 1 0 offer ⟨50,0⟩ .reverted).accounts 0 = 3000"),
        ("Self", "(applied (initial 3000) 0 0 0 offer usage .success).accounts 0 + net offer usage = 3000"),
    ):
        test = f"Wrong{name}.lean"
        (bad / test).write_text(
            "import GasDifferential\nopen Ghost.GasFees\n"
            "def offer : Offer := ⟨100,20,8,15,7⟩\ndef usage : Usage := ⟨40,30⟩\n"
            f"example : {claim} := by decide\n")
        bridge["must_reject"](bad, test, claim)
    print(f"Checked {len(seen)} public gas results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
