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
    "core/ghosttree/buckets.go": "12648cfd5e74fff9e95964b9677dd55888eef3296ca3a08807140d23cad59dd0",
    "core/ghosttree/bucket_range_test.go": "0f3325c9f5711f176b9bb5fc340c411ae765a064ce397332f84de9dd19007097",
    "core/rawdb/accessors_ghosttree_tags.go": "0a40fd913737b8485e53210f4aaa4baadb857b99ff45ca4fb41c58a06b798a8d",
    "core/ghosttree/depth_32.go": "80164ffcb9ea6706ca824b8076880f712d4f060ed01c29c3f8aeba5879f8bde5",
    "core/ghosttree/history.go": "a217b0c55b4ea96863a2faa21e6d569ba7f164185f0a9814f56d16c82368702a",
    "core/ghosttree/pages.go": "6547095630617eb764ae6636eaf749ac3e1bf8cb5444ceffd8b33c77f6d48f2d",
    "core/ghosttree/page_root_range_test.go": "f7b8d89a615cc6db308574045740f5a7e22b1ed42ae3306468955e79c3bc9d6d",
    "core/ghosttree/serve.go": "bc44c5c9277ed5ebfeffcab14c5bd17841f2bbedadee5d95d9a02eab3542245d",
    "core/ghosttree/tree.go": "378aa64a3844e5730b9a62ad2e16511d0e52baa16a98add1e23f2e2c4f4965ae",
    "core/rawdb/accessors_ghosttree_history.go": "43609016c99e521812c3e6b6726545861b24e08c7ca9234faaa294e562827fac",
    "core/rawdb/schema.go": "a078919b75e8b0679e5b329650d2e9a9c4fdd3f137df204aba33053a8deca193",
    "core/ghosttree/leaf_range.go": "31e1cb0c042591e0011d9139bc0ce05418bb97ae7047d5dfffc570152baa3141",
    "core/ghosttree/leaf_range_test.go": "dc5fef9256a6705ac6e78f9189d5273f9ee34a7c5a9003a8ff966225ba5fbac9",
    "core/rawdb/ghosttree_leaves.go": "e306f27c7b24cb939a7462fa0aa01e3375a4d77f322179598e3fae14d031009d",
    "core/rawdb/ghosttree_page_roots_test.go": "18a8a82796352f6d6c20165772813dac406618f11c1c5cf070df914dc2c799c7",
    "core/rawdb/ghosttree_leaves_test.go": "3b8818c1de4cfcdd9230e1dae7ecf1c69c9d8ad5645316c4ea40973012cd930e",
    "ethdb/pebble/read_iterator.go": "38ce9c7d5f9b2612765b7d3caa4d45b979f5b0a8d500c05d7656a9c79e0c88e3",
    "ethdb/pebble/read_iterator_test.go": "ba9096135f10f5b09c631949d757af5f94260afe6efad2fa8dcde1ded454986c",
    "ethdb/pebble/pebble.go": "5b2f9d4e50dc2aa8e11312d8f93ec8fd7437a4e36c962321813ba6a3988503a8",
    "ethdb/leveldb/leveldb.go": "e77ef77473f70885c6d6a76872c5564290d081754fd4828bbe0abd03d730bd20",
}
TESTS = (
    "SnapshotPageProjection",
    "OrderedLeafProjection",
    "OrderedRootProjection",
    "HistoryPageRootPrefix",
    "GhostTreePageRootCopy",
    "OrderedBucketProjection",
    "BucketScanBounds",
    "BucketOrderedReads",
    "SnapshotBuildUsesCheckedNotes",
    "SnapshotRebuildAfterReorg",
    "HistoryKeepsTheSaltWithTheLeaf",
    "MarkerPagesAreAsOfAnchor",
    "NoteBytes380",
    "HistoryOrderedReads",
    "HistoryOrderedReadBounds",
    "GhostTreeLeafRangeNext",
    "AcquireReadIterator",
)


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the snapshot page mapping for {name}")
    work.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        root = Path(tmp)
        loop = root / "loop.txt"
        bucket_loop = root / "bucket_loop.txt"
        layout = subprocess.check_output(
            ["go", "run", "-mod=readonly", HERE / "project.go", loop, bucket_loop], cwd=node)
        if layout != (HERE / "PageLayout.lean").read_bytes():
            raise SystemExit("The restore page widths or structural projection changed")

        package = node / "core/ghostpir"
        replacements = {
            node / "core/ghosttree/zz_bucket_trace_test.go": bucket_loop,
            node / "core/ghosttree/zz_bucket_rows_test.go": HERE / "bucket_test.go",
            node / "core/rawdb/zz_leaf_projection_test.go": HERE / "range_test.go",
            node / "core/rawdb/zz_root_projection_test.go": HERE / "root_test.go",
            package / "snapshot_loop_test.go": loop,
            package / "snapshot_projection_test.go": HERE / "record_test.go",
        }
        if any(p.exists() for p in replacements):
            raise SystemExit("A snapshot page overlay target already exists")
        overlay = root / "overlay.json"
        overlay.write_text(json.dumps({"Replace": {str(k): str(v) for k, v in replacements.items()}}))
        rows = root / "PageRows.lean"
        ordered = root / "PageReadRows.lean"
        roots = root / "PageRootRows.lean"
        buckets = root / "PageBucketRows.lean"
        result = subprocess.run([
            "go", "test", "-mod=readonly", "-count=1", "-p", "1", "-v", "-overlay", overlay,
            "-run", "^Test(" + "|".join(TESTS) + ")$", "-timeout", "90s",
            "./core/ghostpir", "./core/ghosttree", "./core/rawdb", "./ethdb/pebble",
        ], cwd=node, env={**os.environ, "GHOST_PAGE_ROWS": str(rows), "GHOST_LEAF_ROWS": str(ordered),
                          "GHOST_BUCKET_ROWS": str(buckets), "GHOST_ROOT_ROWS": str(roots)},
            stdout=subprocess.PIPE, text=True, check=False)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        for test in TESTS:
            if result.stdout.count(f"--- PASS: Test{test} (") != 1:
                raise SystemExit(f"Expected exactly one successful Test{test}")
        for observed in (rows, ordered, roots, buckets):
            if observed.read_bytes() != (HERE / observed.name).read_bytes():
                raise SystemExit(f"Compiled observations changed in {observed.name}")
            (work / observed.name).write_bytes(observed.read_bytes())
        (work / "PageLayout.lean").write_bytes(layout)


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
