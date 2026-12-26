"""Check intrinsic gas proofs, fixed node observations and false controls."""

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
    "IntrinsicTypes IntrinsicRules IntrinsicCounts IntrinsicArithmetic IntrinsicAuth "
    "IntrinsicBudget IntrinsicEntry IntrinsicTrial IntrinsicObserved IntrinsicReplay"
).split()
GENERATED = {"IntrinsicRules", "IntrinsicObserved"}
REQUIRED = {"Ghost.Intrinsic." + name for name in (
    "scan keySum counts scanWords wordExact wordLeast dataExact accessResidue accessWord "
    "extrasExact machine exact listPrice schemesAgree recognized tariff extraBounds shapeWords "
    "accountDifference schedule envelope sizes routeBounds costBound allWords totalExact "
    "noExtraWrap minCost routes scheduleGap overflowAt shortOrder tooLarge readyIff entryExact "
    "pricedLists receipt repeated decoded compactExact compiledRows compiledInputs "
    "compiledDomain compiledWords compiledTariff compiledExtras prefixWords checkedProduct byScheme fromLists"
).split()}


def compile_module(work, name, source=HERE):
    path = work / f"{name}.lean"
    original = source / path.name
    if name not in GENERATED:
        shutil.copyfile(original, path)
    require(path.is_file() and path.read_bytes() == original.read_bytes(),
            f"Missing or changed module {name}")
    output = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                           work, LEAN_PATH=str(work))
    return bridge["check_axioms"](output, name)


def drift(work):
    changed = work / "modified"
    extracted = (changed / "IntrinsicRules.lean").read_text()
    expected = (HERE / "IntrinsicRules.lean").read_text().replace("size + 31", "size + 30")
    require(extracted == expected, "Expected a change only in toWordSize")
    compile_module(changed, "IntrinsicTypes")
    compile_module(changed, "IntrinsicRules", changed)
    compile_module(changed, "IntrinsicCounts")
    shutil.copyfile(HERE / "IntrinsicArithmetic.lean", changed / "IntrinsicArithmetic.lean")
    result = subprocess.run([*bridge["LEAN"], "IntrinsicArithmetic.lean"], cwd=changed, text=True,
                            env={**os.environ, "LEAN_PATH": str(changed)},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    require(result.returncode == 1 and "omega could not prove" in result.stdout
            and "(n + 30) / 32" in result.stdout and "(n + 31) / 32" in result.stdout,
            "Expected wordExact to reject the changed Go rounding.\n" + result.stdout)
    print("The word-size proof rejected changed Go rounding.")


def negatives(work):
    bad = work / "negative"
    bad.mkdir(exist_ok=True)
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    for name, claim in (
        ("Word", "wordSize 33 = 1"),
        ("Upper", "wordSize top = 2^59 - 1"),
        ("Bytes", "raw .call ⟨3,1,0,0⟩ = 21048"),
        ("Keys", "raw .call ⟨0,0,2,2⟩ = 25300"),
        ("Creation", "raw .create ⟨33,0,0,0⟩ = 53134"),
        ("Binding", "extra .binding 1 = some 62744"),
        ("Unknown", "extra .account 5 = some 0"),
        ("Commit", "total .coin zero 62744 = 83744"),
        ("Last", "projected .call zero (top - 21000) = none"),
        ("Overflow", "projected .data zero (top - 220999) = some top"),
        ("Ordinary", "(stage .call zero 62744 offer funds pool).purchase.pool = pool"),
        ("Early", "(stage .coin zero 62744 offer funds pool).purchase.initial = offer.limit"),
    ):
        test = f"Wrong{name}.lean"
        (bad / test).write_text(
            "import IntrinsicReplay\nopen Ghost.Intrinsic\n"
            "def zero : Counts := ⟨0,0,0,0⟩\n"
            "def offer : Ghost.GasFees.Offer := ⟨83743,12,2,5,0⟩\n"
            f"example : {claim} := by decide\n")
        bridge["must_reject"](bad, test, claim)


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected intrinsic modules")
    for directory, names in (
        ("txgate", "TxGateLayout Schemes"),
        ("gasfees", "GasTerms GasRules Prepayment Settlement"),
    ):
        for name in names.split():
            compile_module(work, name, HERE.parent / directory)
    seen = set()
    for name in MODULES:
        seen.update(compile_module(work, name))
    require(REQUIRED == seen, f"Changed intrinsic results {sorted(REQUIRED ^ seen)}")
    drift(work)
    negatives(work)
    print(f"Checked {len(seen)} intrinsic gas results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
