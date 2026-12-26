"""Project the typed stored callback and compare the compiled reads."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PINS = {
    "core/blockchain.go": "a99e28bd28875cb409aa82f10bf403275f99d29ef80cbeeafb655e10a1ec81be",
    "core/types/receipt.go": "62e98f2ac5bef9a2a53413b404585d75bc5a9a1e9fa9b7a1877c36efdf0dcda1",
    "core/rawdb/accessors_chain.go": "bb8ac0534f19fbb9c3d337e29966b8303afbefbcd48cada94c51f929f231b7c5",
    "core/ghostpriv/commit.go": "d6a45b6d4fa2ba4176662ea9104af08f0ba0e608eb45271d08d681a7021ea958",
    "rlp/decode.go": "11061c020a6a8c6154fe13e385f8af17ddf5cbd9a1da05f5e2d3427fbbffd2f5",
    "core/history_records_test.go": "df0c80fd3e7ceb4b3497b6bf913c84c00a18cbce6454cf0aa022b6c665257100",
    "core/rawdb/history_receipts_test.go": "0d7e4d75d70a8ac5346b17c9ef79f03395158e997203e6fa9cd2d6f492d65d0e",
}
TESTS = ("StoredTreeRecords", "StoredHistoryProjection", "ReadHistoryReceipts", "BlockReceiptStorage")


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the stored history mapping for {name}")
    work.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=work) as temp:
        root = Path(temp)
        layout = root / "CallbackLayout.lean"
        layout.write_bytes(subprocess.check_output(
            ["go", "run", "-mod=readonly", "-p=1", HERE / "project.go"], cwd=node))
        if layout.read_bytes() != (HERE / layout.name).read_bytes():
            raise SystemExit("Review the projected stored history layout")
        package = node / "core"
        replacements = {
            package / "zz_history_callback_test.go": HERE / "record_test.go",
        }
        if any(path.exists() for path in replacements):
            raise SystemExit("A stored history test overlay target already exists")
        overlay = root / "overlay.json"
        overlay.write_text(json.dumps({"Replace": {str(k): str(v) for k, v in replacements.items()}}))
        rows = root / "CallbackRows.lean"
        result = subprocess.run([
            "go", "test", "-mod=readonly", "-count=1", "-p=1", "-v", "-overlay", overlay,
            "-run", "^Test(" + "|".join(TESTS) + ")$", "-timeout", "240s", "./core/rawdb", "./core",
        ], cwd=node, env={**os.environ, "GHOST_CALLBACK_ROWS": str(rows)},
            text=True, stdout=subprocess.PIPE, check=False)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        for test in TESTS:
            if result.stdout.count(f"--- PASS: Test{test} (") != 1:
                raise SystemExit(f"Expected one passing Test{test}")
        if rows.read_bytes() != (HERE / rows.name).read_bytes():
            raise SystemExit("Review the compiled stored history observations")
        for path in (layout, rows):
            (work / path.name).write_bytes(path.read_bytes())


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
