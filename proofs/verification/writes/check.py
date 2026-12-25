"""Kernel checks for marker storage preservation."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "PairedPaths PlannedWrites PathOrder "
    "WriteLayout WriteRules StorageFrames WriteHistory StorageDomains StorageRows StorageCases "
).split()
REQUIRED = {"Ghost.Writes." + name for name in (
    "reviewed separated projected familyReserved own other elsewhere fixedQuiet otherKey oneWrite "
    "manyWrites table frozenStops readOnly localWrite contextSafe frameWrite isolated cannotShare "
    "staticCallee refused vmSegment exactCount exactWord occupiedWord monotone once unchanged "
    "retained everyMarker domains harmless metadataQuiet separatedEdits guardedAndStored nested "
    "observedWrite preserved scopeRestored allTrials retainedExample chargedAfterClear "
).split()}
REQUIRED.update("Ghost.Writes.Paired." + name for name in (
    "lengthLe xorZero samePosition within siblingDistinct lowerValue sharedRead addedValue belowFork "
    "orderAppend valueAppend remembered noReorder overwritten untouched moveShared "
    "levelSplit sharedKeys distinctKeys plannedValues pathEquivalence branchCapacity parentSavings rootIndex lowRead "
).split())


def main(work):
    for name in ("MarkerStep", "SpendOnce", "OpeningLayout"):
        source = HERE.parent / f"{name}.lean"
        shutil.copyfile(source, work / source.name)
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", source.name], work,
                     LEAN_PATH=str(work))
        bridge["check_axioms"](output, name)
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
    (bad / "Sstore.lean").write_text(
        "import StorageCases\nopen Ghost.Writes\n"
        "example : codeSSTORE ∈ blocked := by decide\n")
    bridge["must_reject"](bad, "Sstore.lean", "claiming frozen frames forbid all writes")
    (bad / "Delegate.lean").write_text(
        "import StorageCases\nopen Ghost.Writes\n"
        "example : codeDELEGATECALL ∉ blocked := by decide\n")
    bridge["must_reject"](bad, "Delegate.lean", "allowing a frozen delegate call")
    (bad / "Marker.lean").write_text(
        "import StorageCases\nopen Ghost.Writes\n"
        "example : (store charged inner.self 17 0 charge.slot).toNat = 0 := by decide\n")
    bridge["must_reject"](bad, "Marker.lean", "clearing the charged coin with a local contract write")
    (bad / "Registry.lean").write_text(
        "import StorageCases\nopen Ghost.Writes\n"
        "example : accountOf .registry = marker .coin := by decide\n")
    bridge["must_reject"](bad, "Registry.lean", "placing the key registry in the coin marker account")
    (bad / "Metadata.lean").write_text(
        "import StorageCases\nopen Ghost.Writes\n"
        "example : (domain .coin ++ [0]).head? = (otherDomain .coin .links ++ [0]).head? := by decide\n")
    bridge["must_reject"](bad, "Metadata.lean", "sharing the index tag with an ordinary marker")
    (bad / "Local.lean").write_text(
        "import StorageCases\nopen Ghost.Writes\n"
        "example : (written 1 0 (inner.self,1)).toNat = 5 := by decide\n")
    bridge["must_reject"](bad, "Local.lean", "retaining the previous local word after a committed clear")
    (bad / "Separation.lean").write_text(
        "import StorageCases\nopen Ghost.Writes\n"
        "example : marker .data = marker .coin := by decide\n")
    bridge["must_reject"](bad, "Separation.lean", "aliasing the two marker accounts")
    for name, claim, reason in (
        ("Fork", "fork 7 8 = 3", "merging the paths before they agree"),
        ("LastWrite", "value (0,0) 0 [((0,0), 1), ((0,0), 2)] = 1",
         "keeping the stale shared slot"),
        ("Reorder", "order [] [((0,0), 3), ((1,0), 5), ((0,0), 8)] = [(1,0), (0,0)]",
         "moving the overwritten slot to the end"),
    ):
        (bad / f"{name}.lean").write_text(
            "import PathOrder\nopen Ghost.Writes.Paired\n"
            f"example : {claim} := by decide\n")
        bridge["must_reject"](bad, f"{name}.lean", reason)
    print(f"Checked {len(seen)} storage preservation results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
