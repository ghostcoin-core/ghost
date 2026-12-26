"""Check selected statement encoders and the current recursive binding slots."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "proofs/src/layers/mod.rs": "7c481a0a2035790097f6c0b61e37787ed5e612ca9a2dc8125c006414b5e701cf",
    "proofs/src/binding.rs": "718998a651b04bdcec218d2e9672dc3efbbd3215556d331cabc3394d206f4c72",
}
NODE_PINS = {
    "core/ghostpriv/bundle.go": "27c4c9f95b1d769ed1bc8d4bd56f879dd073744abf413c0eb11b800eaee35a20",
    "core/ghostpriv/reveal.go": "737b7ad9d7050d0bfdb645d8c7396c31205bb69efa0813c855f1cc49e2aefc50",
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
