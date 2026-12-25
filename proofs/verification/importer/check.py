"""Join the checked iterator, processor, validator and publication modules."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require, run, lean = (bridge[key] for key in ("require", "run", "LEAN"))
MODULES = ("ImportSpec ImportLayout ImportGate ImportPublish ImportBatch "
           "ImportFixtures ImportRows ImportCases").split()
REQUIRED = {"Ghost.Import." + name for name in (
    "atCursor inspectPasses sameLength forwarded statePasses route writeIff writeExists noWrite "
    "receiptLink allTrees noEarlyTrees noProcessorOnRejection failedHandler validationStops "
    "publishIff publishOnly becomesCanonical becomesSide canonicalActions emittedLogs noPublishOnFailure "
    "stepIff succeedsIff fullCount extend firstFailure acceptedPrefix countRows matchesNode "
    "passesValues haltsAtGas batchStopsAtSecond retainsTwo storesOnly"
).split()}

# These objects come from the four preceding checks in the same isolated
# invocation. The processor also verifies its txgate imports.
DEPENDENCIES = {
    "processor": "TxGateLayout TypeGate ProcessorSpec ProcessorLayout ProcessorStep "
                 "ProcessorRun ProcessorPairing ProcessorOutcome",
    "validation": "ValidationTypes ValidationLayout First Body Trees Validation",
    "iteration": "IterationSpec IterationLayout IterationStep IterationCache",
    "publication": "PublicationTypes PublicationLayout ReorgEvents Publication",
}


def main(work):
    for package, names in DEPENDENCIES.items():
        built = work.parent / package
        for name in names.split():
            src = "txgate" if name in ("TxGateLayout", "TypeGate") else package
            text = (HERE.parent / src / f"{name}.lean").read_bytes()
            require((built / f"{name}.lean").read_bytes() == text,
                    f"Review the imported {name} source")
            shutil.copyfile(built / f"{name}.olean", work / f"{name}.olean")
    seen = set()
    for module in MODULES:
        path = work / f"{module}.lean"
        if module not in ("ImportLayout", "ImportRows"):
            shutil.copyfile(HERE / path.name, path)
        require(path.read_bytes() == (HERE / path.name).read_bytes(),
                f"Review the projected {module} module")
        out = run([*lean, "-o", f"{module}.olean", path.name], work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](out, module))
    require(seen == REQUIRED, f"Changed import results {sorted(seen ^ REQUIRED)}")

    for name, claim in (
        ("Header", "((sample .header true).inspect).bodyCalled = true"),
        ("State", "(measured .tx 1 true).states = 1"),
        ("Finalize", "(measured .processor 1 true).finalized = 1"),
        ("Failure", "(measured .gas 2 true).storedMask = 3"),
        ("Head", "(measured .valid 0 false).height = 1"),
        ("Order", "nodeImport {withReceipt with gas := 0, bloom := 42} = .stop (.post .bloom)"),
        ("Missing", "nodeImport (sample .dataLookup true) = .write true {}"),
        ("Logs", "nodeImport withReceipt = .write true ⟨[12],[],9⟩"),
    ):
        test = f"Refuse{name}.lean"
        (work / test).write_text(
            f"import ImportCases\nopen Ghost.Import\nexample : {claim} := by decide\n")
        bridge["must_reject"](work, test, name + " import error")
    for name in ("Gas", "Receipts", "Mode"):
        # Compile the changed projection with a distinct name and require
        # a false proposition, not a parsing or import failure.
        changed = (work / f"Changed{name}.lean").read_text()
        changed = changed.replace("import ImportSpec", "import ImportCases")
        changed = changed.replace("def nodeImport", "def changedImport")
        test = f"Observe{name}.lean"
        (work / test).write_text(changed +
            "\nopen Ghost.Import\nexample : changedImport withReceipt = "
            ".write true ⟨[12],[14],9⟩ := by decide\n")
        bridge["must_reject"](work, test, "changed " + name + " projection")
    print(f"Checked {len(seen)} composed import results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
