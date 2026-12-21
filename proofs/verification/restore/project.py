"""Link the arithmetic checks to the node selected by the real-node test."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "params.go": "8cb9f22bb245eec512c21efd49c21f014b73ce82f6765d00594b0cabc7d73fd2",
    "database.go": "f7ca86e585814fe1ab9c3fa1f3ee0d1172e6c2f11a713251fdbeb357b55c2b6a",
    "ring.go": "c268bea367e5b06b8d098cbd4d60f5c0d70d57f015e513bcead90ebb256b59cd",
}
TESTS = ("Params", "NTTMultipliesInTheRing", "SwitchModulusRounds",
         "RestoreArithmetic", "MaxWidthRestore")


def project(node, work):
    package = node / "core/ghostpir"
    for name, digest in PINS.items():
        if sha256((package / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the restore arithmetic mapping for {name}")
    work.mkdir()
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({
        "Replace": {str(package / "record_test.go"): str(HERE / "record_test.go")}
    }))
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^Test(" + "|".join(TESTS) + ")$", "./core/ghostpir"
    ], cwd=node, env={**os.environ, "GHOST_RESTORE_WORDS": str(work)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for test in TESTS:
        if result.stdout.count(f"--- PASS: Test{test} (") != 1:
            raise SystemExit(f"Expected one pass for Test{test}")
    for name in ("Parameters.lean", "RestoreRows.lean"):
        if (work / name).read_bytes() != (HERE / name).read_bytes():
            raise SystemExit(f"Node results changed for {name}")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
