"""Check the gas trace, its link to header validation and compiled receipts."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require, run, lean = (bridge[key] for key in ("require", "run", "LEAN"))
MODULES = ("BlockGasSpec BlockGasLayout BlockGasStep BlockGasTrace BlockGasImport "
           "BlockGasFixtures BlockGasRows BlockGasCases").split()
REQUIRED = {"Ghost.BlockGas." + name for name in (
    "reserveIff refundIff costs givesBack bounded exactStep shortPool noOverflow mustReserve "
    "chargeCons forecastExact runIff total forecastLengths receiptSum entries lastGas fitsAppend "
    "readAt everyReceipt observed charged processorGas writtenGas differentTotal includedAmount "
    "poolCount receiptCount observedPool observedReceipts mixed mixedEnd mixedShort exactBound "
    "justEnough creditBound refusal"
).split()}


def main(work):
    # Reuse the fresh importer objects, including its checked prerequisites.
    previous = work.parent / "importer"
    for name in ("ImportSpec", "ImportLayout", "ImportGate"):
        require((previous / f"{name}.lean").read_bytes() ==
                (HERE.parent / "importer" / f"{name}.lean").read_bytes(),
                f"Review the {name} dependency")
    for name in ("TxGateLayout TypeGate ProcessorSpec ProcessorLayout ProcessorStep "
                 "ProcessorRun ProcessorPairing ProcessorOutcome ValidationTypes ValidationLayout "
                 "First Body Trees Validation IterationSpec IterationLayout IterationStep "
                 "IterationCache ImportSpec ImportLayout ImportGate").split():
        shutil.copyfile(previous / f"{name}.olean", work / f"{name}.olean")
    seen = set()
    for module in MODULES:
        path = work / f"{module}.lean"
        if module not in ("BlockGasLayout", "BlockGasRows"):
            shutil.copyfile(HERE / path.name, path)
        require(path.read_bytes() == (HERE / path.name).read_bytes(),
                f"Review the projected {module} module")
        out = run([*lean, "-o", f"{module}.olean", path.name], work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](out, module))
    require(seen == REQUIRED, f"Changed block gas results {sorted(seen ^ REQUIRED)}")
    for name, claim in (
        ("Limit", "run ⟨49,0⟩ sample ≠ none"),
        ("Charge", "charge sample = 50"),
        ("Pool", "(run ⟨50,0⟩ sample).map Trace.meter = some ⟨0,44⟩"),
        ("Short", "nodeReserve 12 13 = some 0"),
        ("Refund", "nodeReturn (cap - 1) 1 = some 0"),
        ("Revert", "(needed account).success = true"),
        ("Native", "(needed { privateTx with returned := 7 }).net = 5"),
        ("Root", "(needed rootTx).net = 12"),
        ("Cumulative", "(line ⟨12,cap - 13⟩ privateTx).total = 0"),
        ("Binding", "(needed binding).net = binding.limit"),
    ):
        test = f"Refuse{name}.lean"
        (work / test).write_text(
            f"import BlockGasCases\nopen Ghost.BlockGas\nexample : {claim} := by decide\n")
        bridge["must_reject"](work, test, name + " gas error")

    for name, claim in (
        ("Charge", "nodeReserve 12 12 = some 0"),
        ("Return", "nodeReturn (cap - 2) 1 = some (cap - 1)"),
        ("Root", "(nodeCost {tx := {kind := 0x56}, limit := 0} .publicRoot).take = 0"),
    ):
        test = f"Observe{name}.lean"
        changed = (work / f"Changed{name}.lean").read_text()
        (work / test).write_text(
            changed + f"\nopen Ghost.BlockGas\nexample : {claim} := by decide\n")
        bridge["must_reject"](work, test, "changed " + name + " projection")
    print(f"Checked {len(seen)} block gas results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
