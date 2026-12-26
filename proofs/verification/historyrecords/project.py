"""Project typed receipt operations and compare compiled decoder observations."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PINS = {
    "core/ghostpriv/commit.go": "d6a45b6d4fa2ba4176662ea9104af08f0ba0e608eb45271d08d681a7021ea958",
    "core/ghostpriv/ghostpriv.go": "db4ff21d2b747360f52b8b16f7b30394457f537cc4899a758000b74ffcdd07cf",
    "core/ghostpriv/reveal.go": "650c1e28bfab5bbc826cc8ccddb50ac16fde5669470f1935de00cd5fa7f62aa7",
    "core/ghostpriv/policy_reveal.go": "e7bc761bc3d3a621b56c4f30cacf008324e902e9027dbad98a686deb890ae1e3",
    "core/ghostpriv/history_records_test.go": "35d7fe1adbdd131e213577f4bc036c1a6292033e078d526c707fc39e7450ec31",
    "core/ghostpriv/history_old_note_test.go": "2e9d52e60147bfa43312aef0ab7cf16021e75b7a99573166f0d91100b8257d00",
}
TESTS = (
    "HistoryRecordRun", "HistoryRecordRunAcrossGaps", "HistoryRecordsGrowth",
    "HistoryRecordSaltOwnership", "HistoryRecordFirstError", "HistoryRecordsMissingEntries",
    "HistoryRecordsOldNoteCommitLog", "HistoryRecordProjection",
)


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the history record mapping for {name}")
    work.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=work) as temp:
        root = Path(temp)
        layout = root / "HistoryRecordLayout.lean"
        layout.write_bytes(subprocess.check_output(
            ["go", "run", "-mod=readonly", "-p=1", HERE / "project.go"], cwd=node))
        if layout.read_bytes() != (HERE / layout.name).read_bytes():
            raise SystemExit("Review the projected history record layout")
        package = node / "core/ghostpriv"
        replacements = {
            package / "zz_record_rows_test.go": HERE / "record_test.go",
        }
        if any(path.exists() for path in replacements):
            raise SystemExit("A history record test overlay target already exists")
        overlay = root / "overlay.json"
        overlay.write_text(json.dumps({"Replace": {str(k): str(v) for k, v in replacements.items()}}))
        rows = root / "HistoryRecordRows.lean"
        result = subprocess.run([
            "go", "test", "-mod=readonly", "-count=1", "-p=1", "-v", "-overlay", overlay,
            "-run", "^Test(" + "|".join(TESTS) + ")$", "-timeout", "240s", "./core/ghostpriv",
        ], cwd=node, env={**os.environ, "GHOST_RECEIPT_ROWS": str(rows)},
            text=True, stdout=subprocess.PIPE, check=False)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        for test in TESTS:
            if result.stdout.count(f"--- PASS: Test{test} (") != 1:
                raise SystemExit(f"Expected one passing Test{test}")
        if rows.read_bytes() != (HERE / rows.name).read_bytes():
            raise SystemExit("Review the compiled history record observations")
        for path in (layout, rows):
            (work / path.name).write_bytes(path.read_bytes())


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
