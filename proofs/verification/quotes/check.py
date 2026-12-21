"""Kernel checks for wallet and node fee agreement."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "NextPrice Agreement Reuse WalletPrice PriceRows PriceChecks "
).split()
REQUIRED = {"Ghost.Quote." + name for name in (
    "neutral childAgreement falling rising headroom nativeRange first preceding hasPrevious computed "
    "inclusionCover acceptedOfNode nodeOfAccepted agreement acceptedCover windowEnds safeNumbers "
    "freshFee nextSameWindow beforeRollover carryWindow reuse expired currentAtRollover classBounds "
    "positivePrice safeQuote exactNative nativeNode dataReserve coinFields recorded oldFee atCover "
    "futureSlot highHeight oddLimit reserveLimit "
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
    (bad / "TwoBack.lean").write_text(
        "import PriceChecks\nopen Ghost.Quote\n"
        "example : accepted changing 8 Ghost.Bundle.firstGas (pageFee 8 Ghost.Bundle.firstGas) 8 := by decide\n")
    bridge["must_reject"](bad, "TwoBack.lean", "reuse from two windows ago")
    (bad / "Uncovered.lean").write_text(
        "import PriceChecks\nopen Ghost.Quote\n"
        "example : accepted changing 1 Ghost.Bundle.firstGas (pageFee 8 Ghost.Bundle.firstGas) 12 := by decide\n")
    bridge["must_reject"](bad, "Uncovered.lean", "sending above the cover limit")
    (bad / "Last.lean").write_text(
        "import PriceChecks\nopen Ghost.Quote\n"
        "example : ready changing 3 Ghost.Bundle.firstGas 8 := by decide\n")
    bridge["must_reject"](bad, "Last.lean", "starting a proof in the last slot")
    (bad / "Odd.lean").write_text(
        "import PriceChecks\nopen Ghost.Quote\n"
        "example : nextBase ⟨5001,5001,20000⟩ = 22500 := by decide\n")
    bridge["must_reject"](bad, "Odd.lean", "ignoring the odd gas limit")
    (bad / "Huge.lean").write_text(
        "import PriceChecks\nopen Ghost.Quote\n"
        "example : remaining 9007199254740987 = 2 := by decide\n")
    bridge["must_reject"](bad, "Huge.lean", "one extra block near the browser integer limit")
    print(f"Checked {len(seen)} wallet fee results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
