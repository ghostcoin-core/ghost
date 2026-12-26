"""Extract the node's snapshot controls and record compiled StateDB observations."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/state/journal.go": "43efab8be85f1e21f1325a81041a6fa0ee171576a2a7259ec546753fa845822a",
    "core/state/statedb.go": "9f1abd2db785386899d9cabbbd3d2bd4a51001d1d63ed4c6fff6fb09f04812c8",
    "core/state/state_object.go": "14dced452c9bbcdea8172acba4381a33b72c2be219d431c7dac51fd2e2b266e5",
    "core/state/access_list.go": "0f3e4d9e22d14ab7478812d24725442647dfddfe3fe3e98964262838a9101de1",
    "core/state/transient_storage.go": "3fa64b96916ed5f14b57a157a9ee59f5a0feff59579bf01548769258096d53f9",
    "core/ghostpriv/commit.go": "d6a45b6d4fa2ba4176662ea9104af08f0ba0e608eb45271d08d681a7021ea958",
    "core/ghostpriv/ghostpriv.go": "db4ff21d2b747360f52b8b16f7b30394457f537cc4899a758000b74ffcdd07cf",
}


def extract(node, work):
    tool = work / "project"
    subprocess.run(
        ["go", "build", "-o", tool, HERE / "project.go"], check=True,
        env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"},
    )
    source = subprocess.check_output([tool, node])
    if source != (HERE / "Snapshot.lean").read_bytes():
        raise SystemExit("StateDB or sort.Search extraction changed")
    (work / "Snapshot.lean").write_bytes(source)

    # Change copies only, after the pin check, to exercise the AST projection.
    changed = work / "changed"
    state = changed / "core/state"
    state.mkdir(parents=True)
    for name in ("journal.go", "statedb.go", "state_object.go"):
        (state / name).write_bytes((node / "core/state" / name).read_bytes())
    for name, old, new, failure in (
        ("statedb.go", ".id >= revid", ".id > revid", None),
        ("statedb.go", "[:idx]", "[:idx+1]", None),
        ("state_object.go", "prevalue: prev,", "prevalue: value,", "changed entry source"),
        ("journal.go", "i >= snapshot", "i > snapshot", "expected"),
        ("journal.go", "ch.key, ch.prevalue)", "ch.key, ch.key)", "unexpected storageChange undo"),
    ):
        path = state / name
        original = path.read_text()
        if old not in original:
            raise SystemExit(f"Missing control expression: {old}")
        path.write_text(original.replace(old, new, 1))
        result = subprocess.run([tool, changed], capture_output=True, check=False)
        path.write_text(original)
        if failure is None:
            if result.returncode != 0 or result.stdout == source:
                raise SystemExit(f"Expected different Lean output for {new}")
        elif result.returncode == 0 or failure not in result.stderr.decode():
            raise SystemExit(f"Expected projection to reject {new}")
    print("Checked snapshot extraction and five source controls.", flush=True)


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the snapshot and rollback mapping for {name}")
    work.mkdir()
    extract(node, work)
    target = node / "core/state/rollback_verify_test.go"
    if target.exists():
        raise SystemExit("Rollback overlay path already exists")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "record_test.go")}}))
    rows = work / "Observed.lean"
    result = subprocess.run(
        ["go", "test", "-mod=readonly", "-count=1", "-overlay", str(overlay),
         "-v", "-run", "^TestRollbackProjection$", "./core/state"],
        cwd=node, text=True, check=False, stdout=subprocess.PIPE,
        env={**os.environ, "GHOST_ROLLBACK_ROWS": str(rows)},
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestRollbackProjection (") != 1:
        raise SystemExit("Expected one successful StateDB overlay run")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Compiled StateDB or coin/data observations changed")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
