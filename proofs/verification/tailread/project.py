"""Extract the typed restore guards, compile the observed reader and run disk-backed checks."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PINS = {
    "core/ghosttree/restore.go": "51be2fbc764def7b5d99c968d00006d278fa55f242a49488db9e7c873abfd5e7",
    "core/ghosttree/restore_range_test.go": "b8b9104994729487d280ededa32b6179238ecc6134e87015dbae1e020ec8a423",
    "core/ghosttree/restore_test.go": "af4493f965400a1f24960d83521fe2f594d4cc52914e6d545f8b14895bf546fa",
    "core/ghosttree/tree.go": "d973e9cc4cd93c1c2181ed9dd5082374c712b3af6f992e672a144839a46921e7",
    "core/ghosttree/pages.go": "6547095630617eb764ae6636eaf749ac3e1bf8cb5444ceffd8b33c77f6d48f2d",
    "core/ghosttree/history.go": "a217b0c55b4ea96863a2faa21e6d569ba7f164185f0a9814f56d16c82368702a",
    "core/ghosttree/sync.go": "5b10694b762480a84850afd04d67850103f52c47a7afd21428faea7a1c06cf03",
    "core/ghosttree/buckets.go": "12648cfd5e74fff9e95964b9677dd55888eef3296ca3a08807140d23cad59dd0",
    "core/ghosttree/serve.go": "4e951c0e4dfc392264eaf74ecb5cdeda7e896db85da2c6938665eccac24e7604",
    "core/ghosttree/leaf_range.go": "31e1cb0c042591e0011d9139bc0ce05418bb97ae7047d5dfffc570152baa3141",
    "core/ghosttree/leaf_range_test.go": "ada037552fe61a3ef28447723c85806b7a0f43fab76493e10976a287638b35dd",
    "core/ghosttree/depth_32.go": "80164ffcb9ea6706ca824b8076880f712d4f060ed01c29c3f8aeba5879f8bde5",
    "core/rawdb/accessors_ghosttree_history.go": "43609016c99e521812c3e6b6726545861b24e08c7ca9234faaa294e562827fac",
    "core/rawdb/ghosttree_leaves.go": "fed7061e94e8ade59825bdb4180a79d1f556d468f8db3eed4eae33a627cf5386",
    "core/rawdb/schema.go": "a078919b75e8b0679e5b329650d2e9a9c4fdd3f137df204aba33053a8deca193",
    "ethdb/pebble/read_iterator.go": "38ce9c7d5f9b2612765b7d3caa4d45b979f5b0a8d500c05d7656a9c79e0c88e3",
}
TESTS = (
    "RestoreRunLength", "RestoreTailOrderedRuns", "RestoreTailReadsOnlyAppendsAndBoundaries",
    "RestoreTailRejectsIncompleteHistoryAtomically", "RestoreTailChecksCompletedPagesAndRollovers",
    "TailReadProjection",
)


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the restore run mapping for {name}")
    work.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=work) as temp:
        root = Path(temp)
        loop = root / "loop.txt"
        layout = root / "TailLayout.lean"
        layout.write_bytes(subprocess.check_output(
            ["go", "run", "-mod=readonly", HERE / "project.go", loop], cwd=node))
        if layout.read_bytes() != (HERE / layout.name).read_bytes():
            raise SystemExit("Review the projected restore run layout")
        package = node / "core/ghosttree"
        replacements = {
            package / "zz_tail_loop_test.go": loop,
            package / "zz_tail_rows_test.go": HERE / "record_test.go",
        }
        if any(path.exists() for path in replacements):
            raise SystemExit("A restore run test overlay target already exists")
        overlay = root / "overlay.json"
        overlay.write_text(json.dumps({"Replace": {str(k): str(v) for k, v in replacements.items()}}))
        rows = root / "TailRows.lean"
        result = subprocess.run([
            "go", "test", "-mod=readonly", "-count=1", "-p=1", "-v", "-overlay", overlay,
            "-run", "^Test(" + "|".join(TESTS) + ")$", "-timeout", "240s", "./core/ghosttree",
        ], cwd=node, env={**os.environ, "GHOST_TAIL_ROWS": str(rows)},
            text=True, stdout=subprocess.PIPE, check=False)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        for test in TESTS:
            if result.stdout.count(f"--- PASS: Test{test} (") != 1:
                raise SystemExit(f"Expected one passing Test{test}")
        if rows.read_bytes() != (HERE / rows.name).read_bytes():
            raise SystemExit("Review the compiled restore run observations")
        for path in (layout, rows):
            (work / path.name).write_bytes(path.read_bytes())


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
