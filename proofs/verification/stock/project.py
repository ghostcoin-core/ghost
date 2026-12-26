"""Check the outstanding value recorded by the selected node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/state_processor.go": "afbd94b0219c572922f127ee02950ba4d5a9f0a2c00c53a5939a0a3643806b34",
    "core/ghostpriv/ghostpriv.go": "db4ff21d2b747360f52b8b16f7b30394457f537cc4899a758000b74ffcdd07cf",
    "core/ghostpriv/commit.go": "d6a45b6d4fa2ba4176662ea9104af08f0ba0e608eb45271d08d681a7021ea958",
    "core/ghostpriv/bundle.go": "27c4c9f95b1d769ed1bc8d4bd56f879dd073744abf413c0eb11b800eaee35a20",
    "core/ghostpriv/reveal.go": "737b7ad9d7050d0bfdb645d8c7396c31205bb69efa0813c855f1cc49e2aefc50",
    "core/ghostpriv/policy_reveal.go": "e7bc761bc3d3a621b56c4f30cacf008324e902e9027dbad98a686deb890ae1e3",
    "core/ghostpriv/policy_action.go": "b9de05c1c581a762cf1b9b30740d3cbd635357b85b2816d8e0e3abc838cd934c",
    "core/ghostpriv/escrow.go": "38de2a909db3cf77d6a3b7b6c01b2328d7d8d48d0460935ecfb7658c13b37c14",
    "core/ghosttree/tree.go": "378aa64a3844e5730b9a62ad2e16511d0e52baa16a98add1e23f2e2c4f4965ae",
    "core/ghostpriv/policy_reveal_test.go": "5183eca8208d0fbd7e5fa89fe4c2b9e4b9661c0526021196fc1356a473cab5b2",
    "core/ghostpriv/reveal_test.go": "603df3abd715914745368cd021da45ddba846cea6fd8df5b1ecb129bd45f7b8d",
    "core/ghostpriv/data_commit_test.go": "349495bb5a2f845d4d0677c7e33273f4340cf3b698a29fd0363aa905f599e20a",
    "core/ghostpriv/bundle_block_test.go": "1aea2f98e0faca5d845d3ab9efaf8fa9efe949401c05158720f4c9284aec72e1",
    "core/ghostpriv/data_reveal_test.go": "be30abf8153c1480979a8018f918ee9bcfbd4c4ac7ddaf3308cf35f3afd0379f",
    "core/ghostpriv/helpers_test.go": "7d07ed83f6d6836f07793b79b89d71deced8ba1fd6b267dd8e7cdddf038cd856",
}


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the supply mapping for {name}")
    work.mkdir()
    overlay = work / "overlay.json"
    dst = node / "core/ghostpriv/stock_record_test.go"
    if dst.exists():
        raise SystemExit("Supply overlay already exists")
    overlay.write_text(json.dumps({"Replace": {str(dst): str(HERE / "record_test.go")}}))
    rows = work / "StockRows.lean"
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^TestTrackedSupply$", "./core/ghostpriv"
    ], cwd=node, env={**os.environ, "GHOST_STOCK_RECORD": str(rows)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestTrackedSupply (") != 1:
        raise SystemExit("Expected exactly one supply test")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Node supply records changed")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
