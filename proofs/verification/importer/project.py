"""Project the selected normal block-import loop and run its compiled overlay."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CHAIN = "80f6000c62a2ec5eaa3e74f3371d57e07f40f07bc65d6d3b0ebe3176709b2636"


def project(node, work):
    source = node / "core/blockchain.go"
    raw = source.read_bytes()
    if sha256(raw).hexdigest() != CHAIN:
        raise SystemExit("Review import branching, error routing and state forwarding")
    work.mkdir()
    exe = work / "project"
    subprocess.run(["go", "build", "-o", exe, HERE / "project.go"],
                   env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"}, check=True)
    layout = work / "ImportLayout.lean"
    layout.write_bytes(subprocess.check_output([exe, source]))
    if layout.read_bytes() != (HERE / layout.name).read_bytes():
        raise SystemExit("Unexpected import projection")

    # Run the extractor itself after each edit, beyond the digest guard.
    for tag, old, new in (
        ("Gas", "statedb, receipts, usedGas); err", "statedb, receipts, 0); err"),
        ("Receipts", "statedb, receipts, usedGas); err", "statedb, nil, usedGas); err"),
        ("Mode", "if !setHead {\n\t\t\t// Don't set the head",
         "if setHead {\n\t\t\t// Don't set the head"),
        ("Log", "block, receipts, logs, statedb, false)", "block, receipts, nil, statedb, false)"),
        ("Parent", "state.New(parent.Root, bc.stateCache, bc.snaps)\n\t\tif err",
         "state.New(block.Root(), bc.stateCache, bc.snaps)\n\t\tif err"),
        ("Entry", "bc.insertChain(chain, true, true)", "bc.insertChain(chain, false, true)"),
    ):
        if raw.count(old.encode()) != 1:
            raise SystemExit(f"Review the {tag} import control")
        changed = work / f"{tag}.go"
        changed.write_bytes(raw.replace(old.encode(), new.encode()))
        trial = subprocess.run([exe, changed], capture_output=True, check=False)
        if tag in ("Gas", "Receipts", "Mode"):
            if trial.returncode or trial.stdout == layout.read_bytes():
                raise SystemExit(f"Expected a changed {tag} projection")
            (work / f"Changed{tag}.lean").write_bytes(trial.stdout)
        elif trial.returncode == 0 or b"review import step" not in trial.stderr:
            raise SystemExit(f"Expected refusal of changed {tag} forwarding")

    rows = work / "ImportRows.lean"
    overlay = work / "overlay.json"
    dst = node / "core/import_observations_test.go"
    overlay.write_text(json.dumps({"Replace": {str(dst): str(HERE / "record_test.go")}}))
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-v", "-overlay", overlay,
        "-run", "^TestImportProjection$", "./core"
    ], cwd=node, env={**os.environ, "IMPORT_ROWS": str(rows)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestImportProjection (") != 1:
        raise SystemExit("Expected exactly one compiled import test")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Block import observations changed")


if __name__ == "__main__":
    project(*(Path(p).resolve() for p in sys.argv[1:]))
