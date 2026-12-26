"""Check the stored callback against freshly checked receipt and record modules."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
MODULES = ["Callback" + part for part in "Layout Storage Budget Read Trials Rows Checks".split()]
REQUIRED = {"Ghost.HistoryCallback." + name for name in (
    "sameGate sameStored strip ordinaryBlooms guarded retryOriginal exactFields validRows "
    "minimum eligible roomFits noGrowth lastProbe skipBlooms "
    "sameRead sameCallback onlyBody oneReceiptRead countFirst invalidStatus acceptedRows "
    "refuseLog malformedBatch returnedCopies observedCoverage callbackDifferential"
).split()}


def dependencies(work):
    # The standalone receiptfields checker builds TypeGate itself. In a
    # combined build these checked sources live under txgate instead.
    for folder, names in (
        ("txgate", ["TxGateLayout", "TypeGate"]),
        ("receiptfields", "ReceiptValues ReceiptLayout ReceiptCodec ReceiptRoute ReceiptWalk ReceiptReaders".split()),
        ("historyrecords", ["HistoryRecord" + n for n in "Layout Shape Run Plan Cover Salt API Copy".split()]),
    ):
        source = HERE.parent / folder
        prior = work.parent / folder
        if folder == "txgate" and not prior.is_dir():
            prior = work.parent / "receiptfields"
        for name in names:
            original = source / f"{name}.lean"
            checked = prior / original.name
            obj = prior / f"{name}.olean"
            require(checked.is_file() and obj.is_file() and checked.read_bytes() == original.read_bytes(),
                    f"Recheck {folder} before historycallback, missing or changed {name}")
            shutil.copyfile(obj, work / obj.name)


def controls(work):
    preamble = (
        "import CallbackChecks\nopen Ghost.HistoryCallback Ghost.ReceiptFields\n"
        "def b : Bloom := fun _ => 7\n"
        "def good : Source := ⟨5,some [⟨[1],0,[]⟩]⟩\n"
        "def bad : Source := ⟨5,some [⟨[2],0,[]⟩]⟩\n"
        "def size : Ghost.HistoryRecords.Growth := ⟨fun _ n => n,fun _ _ => Nat.le_refl _⟩\n"
        "def read := callback (optimizedReader b) size fixture\n"
    )
    bridge["reject_examples"](work, preamble, [
        ("RawBloom", "ordinary b good = (forHistory b 1 good).result", "losing the ordinary bloom"),
        ("CheckStatus", "(forHistory b 1 bad).result.isSome = true", "accepting an invalid status"),
        ("OnError", "(forHistory b 1 bad).fallback = false", "omitting the original diagnostic"),
        ("Minimum", "(forHistory b 2 good).fallback = false", "preallocating above the size bound"),
        ("Room", "grows 7 7 = false", "omitting the end-of-list slot"),
        ("Missing", "(read none good).result = .history (.records [])", "accepting a missing body"),
        ("NoTx", "(read (some 0) bad).accesses = [.body,.receipts]", "reading receipts with no transactions"),
        ("Order", "(read (some 1) good).accesses = [.receipts,.body]", "reading receipts before body validation"),
        ("Count", "(read (some 2) good).result = .wrong 2 1", "swapping actual and expected counts"),
        ("Malformed", "(read (some 1) bad).result = .history (.records [])", "publishing after a status error"),
        ("SecondRead", "(read (some 1) bad).accesses.length = 3", "fetching bytes again on fallback"),
    ])
    layout = (work / "CallbackLayout.lean").read_text()
    for name, old, new, claim in [
        ("Size", "count ≤ bytes / 4", "count < bytes / 4", "attempt 1 4 = true"),
        ("Room", "count + 1", "count", "capacity 4 = 5"),
        ("Grow", "index ≥ room", "index > room", "grows 3 3 = true"),
        ("Empty", "(count = 0)", "(count = 1)", "emptyBody 0 = true"),
        ("Count", "received ≠ count", "received < count", "mismatch 4 3 = true"),
    ]:
        require(layout.count(old) == 1, f"Review the changed guard {old}")
        test = f"ChangedCallback{name}.lean"
        (work / test).write_text(layout.replace(old, new) +
                                 f"\nopen Ghost.HistoryCallback\nexample : {claim} := by decide\n")
        bridge["must_reject"](work, test, f"changing {old} to {new}")


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected callback modules")
    dependencies(work)
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        if name not in {"CallbackLayout", "CallbackRows"}:
            shutil.copyfile(HERE / path.name, path)
        require(path.is_file() and path.read_bytes() == (HERE / path.name).read_bytes(),
                f"Rerun project.py and review {name}")
        output = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                               work, LEAN_PATH=str(work))
        proven = bridge["check_axioms"](output, name)
        require(not seen.intersection(proven), f"Duplicate theorem in {name}")
        seen.update(proven)
    require(seen == REQUIRED, f"Changed callback results {sorted(seen ^ REQUIRED)}")
    controls(work)
    print(f"Checked {len(seen)} stored history callback results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
