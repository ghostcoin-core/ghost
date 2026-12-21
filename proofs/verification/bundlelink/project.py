"""Check selected statement encoders and the current recursive binding slots."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "proofs/src/layers/mod.rs": "97b1efb262e6687f9ca2dd61be25f9cb02f1bb39572adb01ca045b20eedb123e",
    "proofs/src/binding.rs": "718998a651b04bdcec218d2e9672dc3efbbd3215556d331cabc3394d206f4c72",
}
NODE_PINS = {
    "core/ghostpriv/bundle.go": "5c0a1ba2284a072cf2ab959d7c1ac59c65381edddfc518a5b8ac4e7728009300",
    "core/ghostpriv/reveal.go": "650c1e28bfab5bbc826cc8ccddb50ac16fde5669470f1935de00cd5fa7f62aa7",
    "core/types/tx_ghost_bundle.go": "05a356655df43c25d63a1e5e9b3a5a7b40bdc12f398bf8ddedaead0234377646",
}
TESTS = ("GroupedReceiptRows", "BundleInputsLayout", "BundleBodyIsRevealWithoutProof")


def project(node, work):
    work.mkdir()
    for root, paths in ((HERE.parents[2], PINS), (node, NODE_PINS)):
        for name, digest in paths.items():
            if sha256((root / name).read_bytes()).hexdigest() != digest:
                raise SystemExit(f"Review the grouped reveal path for {name}")
    test = node / "core/ghostpriv/grouped_receipt_record_test.go"
    if test.exists():
        raise SystemExit("Grouped receipt overlay already present")
    overlay = work / "grouped.json"
    overlay.write_text(json.dumps({"Replace": {str(test): str(HERE / "record_test.go")}}))
    samples = work / "GroupedSizes.lean"
    data = subprocess.run(
        ["go", "test", "-mod=readonly", "-count=1", "-v", "-overlay", str(overlay),
         "-run", "^Test(" + "|".join(TESTS) + ")$", "./core/ghostpriv"], cwd=node, text=True,
        stdout=subprocess.PIPE, env=dict(os.environ, GHOST_GROUP_ROWS=str(samples)))
    print(data.stdout, end="")
    data.check_returncode()
    for name in TESTS:
        if f"--- PASS: Test{name} (" not in data.stdout:
            raise SystemExit(f"Missing grouped receipt result for {name}")
    if samples.read_bytes() != (HERE / samples.name).read_bytes():
        raise SystemExit("Grouped inputs changed")


if __name__ == "__main__":
    project(*(Path(p).resolve() for p in sys.argv[1:]))
