"""Kernel checks for signed transaction grouping."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "SignatureLayout KeyBytes SignatureContent SignatureLayers SignedOrder ApprovedInput "
    "SignatureExample "
).split()
REQUIRED = {"Ghost.Signed." + name for name in (
    "exactLimb recover byte allKeyBytes keyPrefix location transactionDomain totalBytes parts "
    "exactContent payloadBytes framed slot liftChild compose plan chunk group collection wrapped "
    "exactCount order activeAt countBound orderedWire maskSchedule authorizedSlot approved "
    "repeatBytes defined packed input signedChunk signedGroup signedCollection signedWrapper "
    "activeInput "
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
    (bad / "Reversed.lean").write_text(
        "import SignatureExample\nopen Ghost.Signed\n"
        "example : limb 0 1 = 1 := by decide\n")
    bridge["must_reject"](bad, "Reversed.lean", "a byte-order reversal")
    (bad / "Message.lean").write_text(
        "import SignatureExample\nopen Ghost.Signed\n"
        "example : (content tx)[52]? = some 9 := by decide\n")
    bridge["must_reject"](bad, "Message.lean", "one extra byte of key identity")
    (bad / "Address.lean").write_text(
        "import SignatureExample\nopen Ghost.Signed\n"
        "example : (content tx)[19]? = some 9 := by decide\n")
    bridge["must_reject"](bad, "Address.lean", "account truncation")
    (bad / "Padding.lean").write_text(
        "import SignatureExample\nopen Ghost.Signed\n"
        "example : (payload publicDigest tx.message).length = 108 := by decide\n")
    bridge["must_reject"](bad, "Padding.lean", "a lost context byte")
    (bad / "NoDomain.lean").write_text(
        "import SignatureExample\nopen Ghost.Signed\n"
        "example : (payload publicDigest tx.message)[65]? = some 0 := by decide\n")
    bridge["must_reject"](bad, "NoDomain.lean", "empty transaction context")
    (bad / "OneOver.lean").write_text(
        "import SignatureExample\nopen Ghost.Signed\n"
        "example : limit = 7425 := by decide\n")
    bridge["must_reject"](bad, "OneOver.lean", "one extra child")
    (bad / "Ignored.lean").write_text(
        "import SignatureExample\nopen Ghost.Signed\n"
        "example : packet.port.count = 32 := by decide\n")
    bridge["must_reject"](bad, "Ignored.lean", "counting the inactive signature copies")
    (bad / "Mask.lean").write_text(
        "import SignatureExample\nopen Ghost.Signed\n"
        "example : masks[1]? = some (1,1,221) := by decide\n")
    bridge["must_reject"](bad, "Mask.lean", "a single active trailing slot")
    print(f"Checked {len(seen)} signature grouping results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
