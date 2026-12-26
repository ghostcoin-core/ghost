"""Check receipt acceptance, bounded sizing and salt copies from projected source."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
MODULES = ["HistoryRecord" + part for part in (
    "Layout Shape Run Plan Cover Salt API Copy Trials Rows Checks"
).split()]
REQUIRED = {"Ghost.HistoryRecords." + name for name in (
    "weightBound shape ignoredOutput visibleOutput "
    "scanRow fromOffset resetOffset inspectedPrefix scanCost boundedScan "
    "preserve concatenate sameResult originalOrder payloads firstError noTreeLogs "
    "exactSpace room consumeReserved startScan oncePerRun "
    "chunkBounds singleSalt progression saltWidth afterFrontier independent orderedValues unchanged wireUnchanged saved allCopies "
    "sizingProjection sameSizing stopAtMissing prependRows sameWalk apiOrder orderedPrefix noMissing orderedRefusal "
    "accepted returnedSalts "
    "receiptCoverage receiptDifferential"
).split()}


def controls(work):
    preamble = (
        "import HistoryRecordChecks\nopen Ghost.HistoryRecords\n"
        "def leaf : Header := ⟨.coin,.commit,1,468⟩\n"
        "def reveal : Header := ⟨.coin,.reveal,2,472⟩\n"
        "def dataMark : Header := ⟨.data,.dataReveal,2,21⟩\n"
        "def invalid : Header := ⟨.data,.dataCommit,1,435⟩\n"
        "def auxiliary : Header := ⟨.other,.other,0,0⟩\n"
        "def request : Request := ⟨3,7,[1,2,3]⟩\n"
    )
    bridge["reject_examples"](work, preamble, [
        ("ShortNote", "route ⟨.coin,.commit,1,244⟩ = some [⟨.coin,72,380,true⟩]",
         "reading a long note from the older commit format"),
        ("NoRemainder", "weight reveal = 1", "dropping the coin reveal remainder"),
        ("DataRemainder", "weight dataMark = 2", "counting a data marker twice"),
        ("BeforeFirst", "plan 0 0 = true", "scanning ahead on the first tree log"),
        ("EmptyReceipt", "readRows 0 0 0 (asReceipts [some [],some [some leaf]]) = 1",
         "sizing through an empty receipt"),
        ("GapBudget", "readRows 0 0 0 (asReceipts [some [some leaf,some auxiliary,"
         "some auxiliary,some leaf]]) = 2", "scanning beyond the unrelated log limit"),
        ("SameSlot", "takeCell initial request = takeCell (advance initial request) request",
         "assigning the same salt slot twice"),
        ("ManySlots", "chunk 1 100 = 99", "retaining a salt group larger than the fixed limit"),
        ("MissingReceipt", "runAPI exactSize [some [some leaf],none] = .records []",
         "treating a missing receipt as success"),
        ("MissingLog", "runAPI exactSize [some [some leaf,none]] = runAPI exactSize [some [some leaf]]",
         "returning partial records after a missing log"),
        ("FirstProblem", "runAPI exactSize [some [some invalid,none]] = .failure ⟨0,some 1⟩",
         "reporting a later missing log ahead of a shape error"),
        ("BeforeProblem", "runAPI exactSize [none,some [some invalid]] = .failure ⟨1,some 0⟩",
         "reporting a later shape error ahead of a missing receipt"),
    ])
    layout = (work / "HistoryRecordLayout.lean").read_text()
    for name, old, new, claim in [
        ("Tune", "skipped > needed", "skipped ≥ needed", "stop 1 1 = false"),
        ("Growth", "more > 1", "more ≥ 1", "grow 1 = false"),
        ("Weight", "if h.topics = 2 then 1", "if h.topics = 1 then 1",
         "weight ⟨.coin,.reveal,2,472⟩ = 2"),
        ("Group", "min 16", "min 17", "chunk 1 18 = 16"),
        ("Length", "h.size = 248", "h.size = 249",
         "(route ⟨.coin,.reveal,2,248⟩).isSome = true"),
        ("Index", ".missing ⟨i,some j⟩", ".missing ⟨i,some (j+1)⟩",
         "events [some [none]] = [.missing ⟨0,some 0⟩]"),
    ]:
        require(layout.count(old) == 1, f"Review the projected guard {old}")
        test = f"ChangedHistoryRecord{name}.lean"
        (work / test).write_text(layout.replace(old, new) +
                                 f"\nopen Ghost.HistoryRecords\nexample : {claim} := by decide\n")
        bridge["must_reject"](work, test, f"changing {old} to {new}")


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected receipt modules")
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        if name not in {"HistoryRecordLayout", "HistoryRecordRows"}:
            shutil.copyfile(HERE / path.name, path)
        require(path.is_file() and path.read_bytes() == (HERE / path.name).read_bytes(),
                f"Rerun project.py and review {name}")
        output = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                               work, LEAN_PATH=str(work))
        proven = bridge["check_axioms"](output, name)
        require(not seen.intersection(proven), f"Duplicate theorem in {name}")
        seen.update(proven)
    require(seen == REQUIRED, f"Changed receipt results {sorted(seen ^ REQUIRED)}")
    controls(work)
    print(f"Checked {len(seen)} history record results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
