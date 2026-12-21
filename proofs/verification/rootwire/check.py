"""Kernel checks for root input and verifier path framing."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "RootLayout RootLengths RootFields NetworkOrder ProofRoute WireCases "
).split()
REQUIRED = {"Ghost.RootWire." + name for name in (
    "widths positive countEq exactSize accepts lengthUnique onBoundary sumWidths lengthFrame "
    "uniqueFrame parseOK roundTrip decodeIff headerLen headParts chainExact decodeNode allItems "
    "itemAt noSwap codeExact gated selected uniqueRoute payBytes payFields coinBytes coinFields "
    "lengths widthsOnly maxCount gate both "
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
    (bad / "OnlyHead.lean").write_text(
        "import WireCases\nopen Ghost.RootWire\n"
        "example : fits .payment 11 = true := by decide\n")
    bridge["must_reject"](bad, "OnlyHead.lean", "an empty list of approvals")
    (bad / "TooLong.lean").write_text(
        "import WireCases\nopen Ghost.RootWire\n"
        "example : fits .bundle (byteCount .bundle (2^32)) = true := by decide\n")
    bridge["must_reject"](bad, "TooLong.lean", "a count above the decoder limit")
    (bad / "Cut.lean").write_text(
        "import WireCases\nopen Ghost.RootWire\n"
        "example : fits .payment 94 = true := by decide\n")
    bridge["must_reject"](bad, "Cut.lean", "a missing byte of the message hash")
    (bad / "Shift.lean").write_text(
        "import WireCases\nopen Ghost.RootWire\n"
        "example : fits .bundle 667 = true := by decide\n")
    bridge["must_reject"](bad, "Shift.lean", "a partial second reveal")
    (bad / "Tail.lean").write_text(
        "import WireCases\nopen Ghost.RootWire\n"
        "example : fits .bundle 634 = true := by decide\n")
    bridge["must_reject"](bad, "Tail.lean", "an omitted reveal digest")
    (bad / "Path.lean").write_text(
        "import WireCases\nopen Ghost.RootWire\n"
        "example : pathGate .payment (key .bundle) = true := by decide\n")
    bridge["must_reject"](bad, "Path.lean", "the other key path")
    (bad / "Endian.lean").write_text(
        "import WireCases\nopen Ghost.RootWire\n"
        "example : keyTag [0,0,0,1] = 1 := by decide\n")
    bridge["must_reject"](bad, "Endian.lean", "reversing key path byte order")
    (bad / "Reverse.lean").write_text(
        "import WireCases\nopen Ghost.RootWire\n"
        "example : (head 1)[0]? = some 1 := by decide\n")
    bridge["must_reject"](bad, "Reverse.lean", "reversing the chain identifier")
    (bad / "Equal.lean").write_text(
        "import WireCases\nopen Ghost.RootWire\n"
        "example : entries .bundle 55031 = entries .payment 55031 := by decide\n")
    bridge["must_reject"](bad, "Equal.lean", "inferring a common count from total size")
    print(f"Checked {len(seen)} root frame results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
