"""Check the indexed marker links recorded by the selected node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/ghosttree/tree.go": "378aa64a3844e5730b9a62ad2e16511d0e52baa16a98add1e23f2e2c4f4965ae",
    "core/ghosttree/indexedset.go": "ef721ea46ed4b249c2b59f8f2fb54c4436db50bb9e89787eea2baad6b9fa632a",
    "core/ghosttree/markerset.go": "7327603487eb91d73ba91b8a0ed6d7d48eb0f1bd2cbecfa6ef3586e49a440aec",
    "core/ghosttree/tree_test.go": "81626494230eed0fa93cd6838d1c773147fe9309501e6ba3236327a53406c38f",
    "params/ghost/treeaccounts.go": "69466b2b47372e3d985b611ef03939086f36959d596433ca2094650ea5451922",
}


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the marker link mapping for {name}")
    work.mkdir()
    overlay = work / "overlay.json"
    dst = node / "core/ghosttree/link_record_test.go"
    overlay.write_text(json.dumps({"Replace": {str(dst): str(HERE / "record_test.go")}}))
    rows = work / "LinkRows.lean"
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^TestRecordedLinks$", "./core/ghosttree"
    ], cwd=node, env={**os.environ, "GHOST_LINKS_RECORD": str(rows)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestRecordedLinks (") != 1:
        raise SystemExit("Expected exactly one marker link test")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Node marker links changed")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
