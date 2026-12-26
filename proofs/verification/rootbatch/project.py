"""Check the root index changes recorded by the selected node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/blockchain.go": "4bc72e1ca822e66aaa32751521d91be3426e6808adc24c0d7f0b81e763e8ebd1",
    "core/ghosttree/roots.go": "4f2d41d84c0d87d0fcde1e96cb1a194171df964d0a2fa8ab7fc330d4d74e16f5",
    "core/ghosttree/roots_test.go": "4c573b92d64c0e83f2f3ed072aa11cf178e3352d398cbdbb4a65862c560fa1a9",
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
    walks = work / "WalkRows.lean"
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^Test(PublicationHistory|ObservedRootComparisons|RootWalkRechecksFork|RootWalkCopiedHeaders)$",
        "./core/ghosttree"
    ], cwd=node, env={**os.environ, "GHOST_ROOT_BATCH_RECORD": str(rows), "GHOST_ROOT_WALKS": str(walks)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestPublicationHistory (") != 1:
        raise SystemExit("Expected exactly one root publication test")
    if "checked 225 ordered moves, 883 interrupted writer positions" not in result.stdout:
        raise SystemExit("Review the changed publication boundaries")
    for name in ("ObservedRootComparisons", "RootWalkRechecksFork", "RootWalkCopiedHeaders"):
        if result.stdout.count(f"--- PASS: Test{name} (") != 1:
            raise SystemExit(f"Expected one Test{name} result")
    if "observed 40 lookups" not in result.stdout or walks.read_bytes() != (HERE / walks.name).read_bytes():
        raise SystemExit("Node root walk observations changed")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Node root publication records changed")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
