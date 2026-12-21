"""Kernel checks for verified group receipts."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "BundleItem BundleCertificate BundleNetwork BundleFees BatchReceipt BundleEnvelope GroupedSizes "
    "GroupedExamples "
).split()
REQUIRED = {"Ghost.Grouped." + name for name in (
    "width parts sameMessage samePayment rowConservation sizes shape byteCount checkedFrame unique "
    "certificate eachPacket atPosition rowBytes rowByte chainSlot constants headerSlot matchesHeader "
    "allOnNetwork oneChain subsequence count fromSuccess prices fees assemble paired balance bounds "
    "ports inOrder atIndex certifiedEffects receipt fieldOffsets range version oneByte reconstruct "
    "recoverWitness recoverAll reference limits order disjoint kept "
).split()}


def main(work):
    modules = "Schedule Reserve Window Fees Match Outcomes Scan Decision Packing Candidate Limits"
    for name in modules.split():
        path = work / f"{name}.lean"
        shutil.copyfile(HERE.parent / "bundle" / path.name, path)
        out = run([*bridge["LEAN"], "-o", f"{name}.olean", path.name], work,
                  LEAN_PATH=str(work))
        bridge["check_axioms"](out, name)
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
    (bad / "Swap.lean").write_text(
        "import GroupedExamples\nopen Ghost.Grouped\n"
        "example : rowOffset 10 = 47 := by decide\n")
    bridge["must_reject"](bad, "Swap.lean", "a marker substituted for a root")
    (bad / "OldNote.lean").write_text(
        "import GroupedExamples\nopen Ghost.Grouped\n"
        "example : envelopeOffset 190 = 191 := by decide\n")
    bridge["must_reject"](bad, "OldNote.lean", "a note starting in the proof")
    (bad / "Truncated.lean").write_text(
        "import GroupedExamples\nopen Ghost.Grouped\n"
        "example : rowOffset 585 < 607 := by decide\n")
    bridge["must_reject"](bad, "Truncated.lean", "omission of the lookup tag")
    (bad / "Price.lean").write_text(
        "import GroupedExamples\nopen Ghost.Grouped\n"
        "example : rowOffset 158 = 163 := by decide\n")
    bridge["must_reject"](bad, "Price.lean", "the payout substituted for its fee")
    (bad / "Shared.lean").write_text(
        "import GroupedExamples\nopen Ghost.Grouped\n"
        "example : rowOffset 42 = rowOffset 10 := by decide\n")
    bridge["must_reject"](bad, "Shared.lean", "the root and marker sharing a position")
    (bad / "Count.lean").write_text(
        "import GroupedExamples\nopen Ghost.Grouped\n"
        "example : Ghost.RootWire.byteCount .bundle 31 = 11 + 31 * 586 := by decide\n")
    bridge["must_reject"](bad, "Count.lean", "a wire body as a verifier row")
    (bad / "Gas.lean").write_text(
        "import GroupedExamples\nopen Ghost.Grouped\n"
        "example : Ghost.Bundle.reserve 32 ≤ Ghost.Bundle.blockLimit := by decide\n")
    bridge["must_reject"](bad, "Gas.lean", "a 32nd payment in one block")
    (bad / "Slots.lean").write_text(
        "import GroupedExamples\nopen Ghost.Grouped\n"
        "example : 233 ≤ Ghost.Layers.capacity := by decide\n")
    bridge["must_reject"](bad, "Slots.lean", "a 233rd entry in the proof")
    (bad / "Missing.lean").write_text(
        "import GroupedExamples\nopen Ghost.Grouped\n"
        "example : (observations.map Prod.fst).length = 9 := by decide\n")
    bridge["must_reject"](bad, "Missing.lean", "a missing reference case")
    print(f"Checked {len(seen)} verified bundle receipt results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
