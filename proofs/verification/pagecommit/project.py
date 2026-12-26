"""Match the typed page-commit loop and replay controlled and disk-backed reads."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PINS = {
    "core/ghosttree/history.go": "a217b0c55b4ea96863a2faa21e6d569ba7f164185f0a9814f56d16c82368702a",
    "core/ghosttree/page_commit_test.go": "0602022fd03c6526a342acb8c1bb0a77a874c383e4f10802180c3caa8e1c302c",
    "core/ghosttree/leaf_range.go": "31e1cb0c042591e0011d9139bc0ce05418bb97ae7047d5dfffc570152baa3141",
    "core/ghosttree/leaf_range_test.go": "dc5fef9256a6705ac6e78f9189d5273f9ee34a7c5a9003a8ff966225ba5fbac9",
    "core/ghosttree/tree.go": "903c0a85b300991b9d39ae0d478c65583544a057943f5b7ec0262937133cc525",
    "core/ghosttree/sync.go": "5b10694b762480a84850afd04d67850103f52c47a7afd21428faea7a1c06cf03",
    "core/ghosttree/pages.go": "6547095630617eb764ae6636eaf749ac3e1bf8cb5444ceffd8b33c77f6d48f2d",
    "core/rawdb/accessors_ghosttree_history.go": "43609016c99e521812c3e6b6726545861b24e08c7ca9234faaa294e562827fac",
    "core/rawdb/ghosttree_leaves.go": "fed7061e94e8ade59825bdb4180a79d1f556d468f8db3eed4eae33a627cf5386",
    "core/rawdb/schema.go": "a078919b75e8b0679e5b329650d2e9a9c4fdd3f137df204aba33053a8deca193",
}
TESTS = ("PageCommitProjection", "HistoryPageCommit", "HistoryPagePrefixBounds", "HistoryPagePrefixErrors")


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the page commit mapping for {name}")
    work.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=work) as temp:
        root = Path(temp)
        loop = root / "loop.txt"
        layout = root / "CommitLayout.lean"
        layout.write_bytes(subprocess.check_output(
            ["go", "run", "-mod=readonly", HERE / "project.go", loop], cwd=node))
        if layout.read_bytes() != (HERE / layout.name).read_bytes():
            raise SystemExit("Review the projected history page layout")
        package = node / "core/ghosttree"
        replacements = {
            package / "zz_commit_loop_test.go": loop,
            package / "zz_commit_rows_test.go": HERE / "record_test.go",
        }
        if any(path.exists() for path in replacements):
            raise SystemExit("A page commit test overlay target already exists")
        overlay = root / "overlay.json"
        overlay.write_text(json.dumps({"Replace": {str(k): str(v) for k, v in replacements.items()}}))
        rows = root / "CommitRows.lean"
        result = subprocess.run([
            "go", "test", "-mod=readonly", "-count=1", "-p=1", "-v", "-overlay", overlay,
            "-run", "^Test(" + "|".join(TESTS) + ")$", "-timeout", "120s", "./core/ghosttree",
        ], cwd=node, env={**os.environ, "GHOST_COMMIT_ROWS": str(rows)},
            text=True, stdout=subprocess.PIPE, check=False)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        for test in TESTS:
            if result.stdout.count(f"--- PASS: Test{test} (") != 1:
                raise SystemExit(f"Expected one passing Test{test}")
        if rows.read_bytes() != (HERE / rows.name).read_bytes():
            raise SystemExit("Review the compiled history page observations")
        for path in (layout, rows):
            (work / path.name).write_bytes(path.read_bytes())


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
