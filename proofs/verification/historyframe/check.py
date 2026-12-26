"""Check the serialized frame, ordered reads and changed-guard controls."""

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
    "HistoryFrameLayout HistorySlots HistoryFrameWrite HistoryBytes HistoryCoverage "
    "HistoryFrameRows HistoryFrameChecks"
).split()
REQUIRED = {"Ghost.HistoryFrame." + name for name in (
    "exactSize frameLength invalidLength outputSize outputOrder slotBounds appendedOrder "
    "sameSlots sameDecode emptyNil nonemptySize slotLength payloadLength encodedLength slotBytes "
    "slotRead readRows readAll headerRead blockRoundTrip oldRoundTrip reversedBytes originalBytes "
    "slotPrefix recoverPayload slotsBytes reencode sameSlotReport sameCoverage noHead invalidHead "
    "lowHead staleHead readEntry gateError malformedBeforeNumber wrongHeight acceptedIff fullCount "
    "writtenCoverage frameCoverage frameDifferential slotsDifferential gateDifferential"
).split()}


def checked_endian(work):
    # Recompile the shared definitions and lemmas here. No cached object or
    # independent proof run is needed to resolve the big-endian functions.
    checked = set()
    for name in ("RangeTags", "NodeFormat"):
        path = work / f"{name}.lean"
        shutil.copyfile(HERE.parent / "range" / path.name, path)
        result = subprocess.run([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                                cwd=work, env={**os.environ, "LEAN_PATH": str(work)},
                                text=True, stdout=subprocess.PIPE, check=False)
        require(result.returncode == 0, f"Could not check {name}.\n{result.stdout}")
        checked.update(bridge["check_axioms"](result.stdout, name))
    require({"Ghost.Range.readBE", "Ghost.Range.sizeOfBE", "Ghost.Range.bytesOnly"} <= checked,
            "Missing shared big-endian results")


def controls(work):
    preamble = (
        "import HistoryFrameChecks\nopen Ghost.HistoryFrame Ghost.Range\n"
        "def tip := be 8 3 ++ List.replicate 32 1\n"
        "def entry (data : Bytes) : Store := ⟨.value tip,List.replicate 32 1,.value data⟩\n"
    )
    bridge["reject_examples"](work, preamble, [
        ("RejectEmpty", "badSize 8 = true", "rejecting a framed empty block"),
        ("RejectShort", "badSize 7 = false", "admitting a short header"),
        ("RejectPartial", "badSize 34 = true", "rejecting exactly two slots"),
        ("RejectTail", "badSize 35 = false", "admitting a trailing partial slot"),
        ("RejectNil", "decodeSlots [] = some []", "allocating the empty slice"),
        ("RejectOrder", "fill 2 (encode 0 [] ++ List.replicate 5 0 ++ [3] ++ List.replicate 12 0) "
         "= [⟨3,0,0⟩,⟨0,0,0⟩]", "reversing the slots"),
        ("RejectHeight", "(covers (entry (encode 1 [])) 2).result = .ok ()", "ignoring the anchor height"),
        ("RejectLengthFirst", "(covers (entry (encode 1 [] ++ [9])) 2).result = .error (.mismatch 1)",
         "checking height before framing"),
        ("RejectEarly", "(covers (entry (encode 4 [])) 4).reads = [.head,.canonical 3]",
         "reading past a behind head"),
        ("RejectStale", "(covers ⟨.value tip,[],.absent⟩ 1).reads = [.head,.canonical 3,.anchor]",
         "reading an anchor under a noncanonical head"),
        ("RejectMissing", "(covers ⟨.absent,[],.absent⟩ 0).result = .ok ()", "accepting an absent head"),
        ("RejectFailed", "(covers ⟨.io 7,[],.absent⟩ 0).result = .error .noHead",
         "replacing a read failure with absence"),
    ])
    layout = (work / "HistoryFrameLayout.lean").read_text()
    for name, old, new, claim in [
        ("Header", "size < 8", "size ≤ 8", "badSize 8 = false"),
        ("Stride", "slotSize : Nat := 13", "slotSize : Nat := 12", "rowCount 25 = 1"),
        ("Head", "size ≠ headSize", "size < headSize", "badHead 41 = true"),
        ("Height", "tip < number", "tip ≤ number", "behind 3 3 = false"),
        ("Mismatch", "applied ≠ number", "applied > number", "wrongNumber 1 2 = true"),
        ("Offset", "b.drop 9", "b.drop 8", "(slotAt (List.replicate 12 0 ++ [1])).position = 1"),
    ]:
        require(layout.count(old) == 1, f"Expected projected expression {old}")
        filename = f"ChangedHistory{name}.lean"
        (work / filename).write_text(layout.replace(old, new) +
                                     f"\nopen Ghost.HistoryFrame\nexample : {claim} := by decide\n")
        bridge["must_reject"](work, filename, f"changing {old} to {new}")


def main(work):
    checked_endian(work)
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        if name not in {"HistoryFrameLayout", "HistoryFrameRows"}:
            shutil.copyfile(HERE / path.name, path)
        require(path.is_file() and path.read_bytes() == (HERE / path.name).read_bytes(),
                f"Recheck the history frame projection in {path.name}")
        output = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                               work, LEAN_PATH=str(work))
        proven = bridge["check_axioms"](output, name)
        require(not seen.intersection(proven), f"Duplicate kernel result in {name}")
        seen.update(proven)
    require(seen == REQUIRED, f"Changed history frame results {sorted(seen ^ REQUIRED)}")
    controls(work)
    print(f"Checked {len(seen)} history frame results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
