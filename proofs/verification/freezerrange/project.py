"""Bind archived read guards and compiled temporary files to the Lean inputs."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PINS = {
    "core/rawdb/freezer_table.go": "73ed73b9421c0b3e99cb1be0bcd80847aba902208d51ed7dedd4387af9ce23ca",
    "core/rawdb/freezer.go": "8ea95588a2d181aab954ee5c37c2680169540678984ab2d0b9f0a8f089f8a80d",
    "core/rawdb/accessors_chain.go": "bb8ac0534f19fbb9c3d337e29966b8303afbefbcd48cada94c51f929f231b7c5",
    "core/rawdb/freezer_reads_test.go": "d5c385cb6de3069afc7e3410e4c5040260c178cd89a638a19dc6e8459b00d919",
}
TESTS = ("FrozenRangeProjection", "FreezerReadPrefixes", "HeadersRLPStorage")


def project(node, work):
    for path, digest in PINS.items():
        if sha256((node / path).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the archived read mapping for {path}")
    work.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=work) as temp:
        base = Path(temp)
        layout = base / "FrozenLayout.lean"
        layout.write_bytes(subprocess.check_output(
            ["go", "run", "-mod=readonly", "-p=1", HERE / "project.go"], cwd=node))
        if layout.read_bytes() != (HERE / layout.name).read_bytes():
            raise SystemExit("Review the translated archived read guards")
        target = node / "core/rawdb/zz_frozen_range_projection_test.go"
        if target.exists():
            raise SystemExit("The archived read overlay target already exists")
        overlay = base / "overlay.json"
        overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "record_test.go")}}))
        rows = base / "FrozenRows.lean"
        result = subprocess.run([
            "go", "test", "-mod=readonly", "-p=1", "-count=1", "-v", "-overlay", overlay,
            "-run", "^Test(" + "|".join(TESTS) + ")$", "-timeout", "180s", "./core/rawdb",
        ], cwd=node, env={**os.environ, "GHOST_FROZEN_ROWS": str(rows)},
            text=True, stdout=subprocess.PIPE, check=False)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        for name in TESTS:
            if result.stdout.count(f"--- PASS: Test{name} (") != 1:
                raise SystemExit(f"Expected one passing Test{name}")
        if rows.read_bytes() != (HERE / rows.name).read_bytes():
            raise SystemExit("Review the compiled archive index, files and observed reads")
        for path in (layout, rows):
            (work / path.name).write_bytes(path.read_bytes())


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
