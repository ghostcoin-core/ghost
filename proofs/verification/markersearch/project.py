"""Project the typed marker guards and compile point and cached search observations."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PINS = {
    "core/ghosttree/tree.go": "378aa64a3844e5730b9a62ad2e16511d0e52baa16a98add1e23f2e2c4f4965ae",
    "core/ghosttree/history.go": "a217b0c55b4ea96863a2faa21e6d569ba7f164185f0a9814f56d16c82368702a",
    "core/ghosttree/sync.go": "5b10694b762480a84850afd04d67850103f52c47a7afd21428faea7a1c06cf03",
    "core/ghosttree/serve.go": "4e951c0e4dfc392264eaf74ecb5cdeda7e896db85da2c6938665eccac24e7604",
    "core/ghosttree/pages.go": "6547095630617eb764ae6636eaf749ac3e1bf8cb5444ceffd8b33c77f6d48f2d",
    "core/ghosttree/depth_32.go": "80164ffcb9ea6706ca824b8076880f712d4f060ed01c29c3f8aeba5879f8bde5",
    "core/ghosttree/sync_test.go": "644486851d3ae3e3a94ee7f4d1cb98029664612ba649b4cadf64745ffc2b04ff",
    "core/ghosttree/sync_window_test.go": "b6d196b4c7d2ca8be80397ffe14cca16bd8f3796c2a4fe264ba255557ca9e03d",
    "core/ghosttree/history_test.go": "f66b5edab249b0d4c391de62383db9c1c7bf24ad407c94df861360e1ca1e53c7",
    "core/ghosttree/marker_search_test.go": "dbd774a3bbd42af59be8d7bf2f3aea451a02196be482c4e3917202afefe2f76d",
    "core/rawdb/accessors_ghosttree_history.go": "43609016c99e521812c3e6b6726545861b24e08c7ca9234faaa294e562827fac",
    "core/rawdb/schema.go": "a078919b75e8b0679e5b329650d2e9a9c4fdd3f137df204aba33053a8deca193",
}
TESTS = (
    "MarkerCountMatchesPointSearch", "MarkerCountLastIndex", "MarkerSearchNewProbeError",
    "SyncMarkerCommitRetryAndReorg", "SyncMarkerReadRetry", "MarkerProjection", "MarkerSeriesCost",
)


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the marker search mapping for {name}")
    work.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=work) as temp:
        root = Path(temp)
        layout = root / "MarkerLayout.lean"
        layout.write_bytes(subprocess.check_output(
            ["go", "run", "-mod=readonly", "-p=1", HERE / "project.go"], cwd=node))
        if layout.read_bytes() != (HERE / layout.name).read_bytes():
            raise SystemExit("Review the projected marker search layout")
        package = node / "core/ghosttree"
        replacements = {
            package / "zz_marker_rows_test.go": HERE / "record_test.go",
        }
        if any(path.exists() for path in replacements):
            raise SystemExit("A marker search test overlay target already exists")
        overlay = root / "overlay.json"
        overlay.write_text(json.dumps({"Replace": {str(k): str(v) for k, v in replacements.items()}}))
        rows = root / "MarkerRows.lean"
        result = subprocess.run([
            "go", "test", "-mod=readonly", "-count=1", "-p=1", "-v", "-overlay", overlay,
            "-run", "^Test(" + "|".join(TESTS) + ")$", "-timeout", "240s", "./core/ghosttree",
        ], cwd=node, env={**os.environ, "GHOST_MARKER_ROWS": str(rows)},
            text=True, stdout=subprocess.PIPE, check=False)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        for test in TESTS:
            if result.stdout.count(f"--- PASS: Test{test} (") != 1:
                raise SystemExit(f"Expected one passing Test{test}")
        if rows.read_bytes() != (HERE / rows.name).read_bytes():
            raise SystemExit("Review the compiled marker search observations")
        for path in (layout, rows):
            (work / path.name).write_bytes(path.read_bytes())


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
