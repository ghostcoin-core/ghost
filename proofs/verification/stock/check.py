"""Kernel checks for outstanding coin and data balances."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "Inventory Tracking Effects Outstanding Forks StockRows StockExamples "
).split()
REQUIRED = {"Ghost.Stock." + name for name in (
    "reserveValue added deposited exchanged enough fromDeposit fromCoin fromData appliedValue "
    "documentCost ignored oneFlow netFlow batchBalance coveredParts eraseOne eraseMany projectChain "
    "splitPool fullValue zeroStart sameHeightValue supplied oneNote dataCap noBalanceLeft seeded "
    "noCharge openedStock spentPart afterDebit keptCoin noCoin sameBacking noExtra fundingWitness "
    "paymentWitness policyWitness resolveWitness finishDocs ledgerTotal coinValue lockValue "
    "measuredPayout measuredPolicy measuredRollback "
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
    bad.mkdir(exist_ok=True)
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    (bad / "Again.lean").write_text(
        "import StockExamples\nopen Ghost.Stock\n"
        "example : coins heldStock = 860 := by decide\n")
    bridge["must_reject"](bad, "Again.lean", "counting the discarded recommit")
    (bad / "NoData.lean").write_text(
        "import StockExamples\nopen Ghost.Stock\n"
        "example : total committedStock = 1000 := by decide\n")
    bridge["must_reject"](bad, "NoData.lean", "ignoring the data reserve")
    (bad / "PayTwice.lean").write_text(
        "import StockExamples\nopen Ghost.Stock\n"
        "example : Samples.input = Samples.change + Samples.amount * 2 + Samples.coinFee := by decide\n")
    bridge["must_reject"](bad, "PayTwice.lean", "two payments from one input")
    (bad / "KeepLock.lean").write_text(
        "import StockExamples\nopen Ghost.Stock\n"
        "example : Samples.locked + Samples.policyFee = 0 := by decide\n")
    bridge["must_reject"](bad, "KeepLock.lean", "omitting the escrow lock")
    (bad / "SpendTip.lean").write_text(
        "import StockExamples\nopen Ghost.Stock\n"
        "example : Samples.docFee = Ghost.Opening.nodeReserve := by decide\n")
    bridge["must_reject"](bad, "SpendTip.lean", "treating the document fee as the whole reserve")
    (bad / "PayOnUndo.lean").write_text(
        "import StockExamples\nopen Ghost.Stock\n"
        "example : Samples.directUndo = Samples.direct := by decide\n")
    bridge["must_reject"](bad, "PayOnUndo.lean", "keeping a payment on rollback")
    (bad / "LostItem.lean").write_text(
        "import StockExamples\nopen Ghost.Stock\n"
        "example : Samples.bundledDoc1 = Samples.bundledDoc2 := by decide\n")
    bridge["must_reject"](bad, "LostItem.lean", "omitting the second data closure")
    (bad / "ZeroCoin.lean").write_text(
        "import StockExamples\nopen Ghost.Stock\n"
        "example : (add empty 0).coins = [0] := by decide\n")
    bridge["must_reject"](bad, "ZeroCoin.lean", "creating an empty coin as change")
    print(f"Checked {len(seen)} outstanding value results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
