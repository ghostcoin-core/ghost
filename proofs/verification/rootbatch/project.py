"""Check the root index changes recorded by the selected node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/blockchain.go": "80f6000c62a2ec5eaa3e74f3371d57e07f40f07bc65d6d3b0ebe3176709b2636",
    "core/ghosttree/roots.go": "222a5dd6f95761089516649d4286b931dd41115013da77b87589876070281530",
    "core/ghosttree/roots_test.go": "fd6492178fc82742a5ce02e3625e47b6f9d29b73eede8089c47a33395a44413f",
    "core/rawdb/accessors_ghosttree.go": "f9e2f9e1251564819fc74aec067e4918dd4c69588ca8b0489646ba7e7c8dd963",
    "core/rawdb/accessors_chain.go": "28faf7c12e687ca73e1f9f4da9561fbfb4c53b0dd85a954420fb29021d7a7e01",
    "core/rawdb/schema.go": "a078919b75e8b0679e5b329650d2e9a9c4fdd3f137df204aba33053a8deca193",
}


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the root publication mapping for {name}")
    work.mkdir()
    overlay = work / "overlay.json"
    dst = node / "core/ghosttree/rootbatch_record_test.go"
    if dst.exists():
        raise SystemExit("Root publication overlay already exists")
    overlay.write_text(json.dumps({"Replace": {str(dst): str(HERE / "record_test.go")}}))
    rows = work / "BatchRows.lean"
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^TestPublicationHistory$", "./core/ghosttree"
    ], cwd=node, env={**os.environ, "GHOST_ROOT_BATCH_RECORD": str(rows)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestPublicationHistory (") != 1:
        raise SystemExit("Expected exactly one root publication test")
    if "checked 225 ordered moves, 883 interrupted writer positions" not in result.stdout:
        raise SystemExit("Review the changed publication boundaries")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Node root publication records changed")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
