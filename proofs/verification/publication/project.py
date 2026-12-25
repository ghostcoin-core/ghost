"""Regenerate publication gates and observations from the selected node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PINS = {
    "core/blockchain.go": "80f6000c62a2ec5eaa3e74f3371d57e07f40f07bc65d6d3b0ebe3176709b2636",
    "core/blockchain_reader.go": "7f6725b691b6bebd0851731cf3e2f41d4b7e42357999270f41652d35436cfc6e",
    "core/events.go": "463ef8900fee061fb0dbb31f81b94d942a6bbe16a0042ccc9450514e3c2dc4c9",
    "core/forkchoice.go": "86093f8c6592b84dea6600749ae8f1747491e6e3e140563b04f600ae90c65d3d",
    "internal/syncx/mutex.go": "845781304a53f803ca8d2500e86267270a2af1d1961321af9f6474eb5653d3cc",
    "event/feed.go": "152c86a90fb59236fed58e4a9d25e7797e2b222601e163a4f07072bcd2c25879",
    "params/ghost/internalnet.go": "dd60ebf403086820fbe6f6fd5cb9c76841882a27916151033af0de83b6fa732f",
}


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the publication projection for {name}")
    work.mkdir(parents=True, exist_ok=True)
    layout = work / "PublicationLayout.lean"
    output = subprocess.check_output(["go", "run", "-mod=readonly", HERE / "project.go"], cwd=node)
    if output != (HERE / layout.name).read_bytes():
        raise SystemExit("Publication gates or node types changed")
    layout.write_bytes(output)
    target = node / "core/publication_projection_test.go"
    if target.exists():
        raise SystemExit("Publication overlay already present")
    with TemporaryDirectory(dir=work) as tmp:
        overlay = Path(tmp) / "overlay.json"
        overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "record_test.go")}}))
        rows = Path(tmp) / "PublicationRows.lean"
        result = subprocess.run([
            "go", "test", "-mod=readonly", "-count=1", "-v", "-overlay", overlay,
            "-run", "^TestPublicationProjection$", "-timeout", "90s", "./core",
        ], cwd=node, env={**os.environ, "GHOST_PUBLICATION_ROWS": str(rows)},
            stdout=subprocess.PIPE, text=True, check=False)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if result.stdout.count("--- PASS: TestPublicationProjection (") != 1:
            raise SystemExit("Expected exactly one compiled publication test")
        if rows.read_bytes() != (HERE / rows.name).read_bytes():
            raise SystemExit("Compiled publication observations changed")
        (work / rows.name).write_bytes(rows.read_bytes())


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
