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
    bridge["reject_examples"](bad, "import SignatureExample\nopen Ghost.Signed\n", (
        ("Reversed", "limb 0 1 = 1", "a byte-order reversal"),
        ("Message", "(content tx)[52]? = some 9", "one extra byte of key identity"),
        ("Address", "(content tx)[19]? = some 9", "account truncation"),
        ("Padding", "(payload publicDigest tx.message).length = 108", "a lost context byte"),
        ("NoDomain", "(payload publicDigest tx.message)[65]? = some 0", "empty transaction context"),
        ("OneOver", "limit = 7425", "one extra child"),
        ("Ignored", "packet.port.count = 32", "counting the inactive signature copies"),
        ("Mask", "masks[1]? = some (1,1,221)", "a single active trailing slot"),
    ))
    print(f"Checked {len(seen)} signature grouping results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
