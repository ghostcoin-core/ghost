"""Project the selected node and run the compiled page comparisons."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PINS = {
    "common/types.go": "3668b91bd6ba0fff1e099a9a7af0437f36d37d003744507e2fab0dacafe8de22",
    "core/ghostpir/databases.go": "ab9c41a92627060f86983584cf1885ad535dbf038f2d87b0019f23b5f0bf1fb4",
    "core/ghostpir/snapshot.go": "2ca6a41981f9ce37dcbee8035665c05de636fc37db29f1516c51277feeda05ae",
    "core/ghostpir/tables.go": "95bf0cf1d8b4419eec429f0c201deac1d02ab299c261c61e2a485c528bf7c822",
    "core/ghostpir/tables_test.go": "c7fc4394df85cf192eb2432bb752940ec44ec61b0da11bfc79fc15ffe1b9ad89",
    "core/ghosttree/buckets.go": "1a3598f4f64f3f4d4a1055bb1420d6ad5d0a76ae7485cd48474d3d14141be223",
    "core/ghosttree/depth_32.go": "80164ffcb9ea6706ca824b8076880f712d4f060ed01c29c3f8aeba5879f8bde5",
    "core/ghosttree/history.go": "04dbb2eb83c23183d7c07b0eed2f89155d252d648b9e60dfaaa3a399b9d1986a",
    "core/ghosttree/pages.go": "6547095630617eb764ae6636eaf749ac3e1bf8cb5444ceffd8b33c77f6d48f2d",
    "core/ghosttree/serve.go": "09c83a22f5991fc542664ddf81316c3c8c71aadc220644af479f8e25faa797df",
    "core/ghosttree/tree.go": "d973e9cc4cd93c1c2181ed9dd5082374c712b3af6f992e672a144839a46921e7",
    "core/rawdb/accessors_ghosttree_history.go": "43609016c99e521812c3e6b6726545861b24e08c7ca9234faaa294e562827fac",
    "core/rawdb/schema.go": "a078919b75e8b0679e5b329650d2e9a9c4fdd3f137df204aba33053a8deca193",
}
TESTS = (
    "SnapshotPageProjection",
    "SnapshotBuildUsesCheckedNotes",
    "SnapshotRebuildAfterReorg",
    "HistoryKeepsTheSaltWithTheLeaf",
    "MarkerPagesAreAsOfAnchor",
    "NoteBytes380",
)


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the snapshot page mapping for {name}")
    work.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        root = Path(tmp)
        loop = root / "loop.txt"
        layout = subprocess.check_output(
            ["go", "run", "-mod=readonly", HERE / "project.go", loop], cwd=node)
        if layout != (HERE / "PageLayout.lean").read_bytes():
            raise SystemExit("The restore page widths or structural projection changed")

        package = node / "core/ghostpir"
        replacements = {
            package / "snapshot_loop_test.go": loop,
            package / "snapshot_projection_test.go": HERE / "record_test.go",
        }
        if any(p.exists() for p in replacements):
            raise SystemExit("A snapshot page overlay target already exists")
        overlay = root / "overlay.json"
        overlay.write_text(json.dumps({"Replace": {str(k): str(v) for k, v in replacements.items()}}))
        rows = root / "PageRows.lean"
        result = subprocess.run([
            "go", "test", "-mod=readonly", "-count=1", "-p", "1", "-v", "-overlay", overlay,
            "-run", "^Test(" + "|".join(TESTS) + ")$", "-timeout", "90s",
            "./core/ghostpir", "./core/ghosttree",
        ], cwd=node, env={**os.environ, "GHOST_PAGE_ROWS": str(rows)},
            stdout=subprocess.PIPE, text=True, check=False)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        for test in TESTS:
            if result.stdout.count(f"--- PASS: Test{test} (") != 1:
                raise SystemExit(f"Expected exactly one successful Test{test}")
        if rows.read_bytes() != (HERE / rows.name).read_bytes():
            raise SystemExit("Compiled snapshot page observations changed")
        (work / "PageLayout.lean").write_bytes(layout)
        (work / rows.name).write_bytes(rows.read_bytes())


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
