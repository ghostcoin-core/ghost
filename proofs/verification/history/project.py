"""Pin History.Sync dependencies and project controls and observations."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/ghosttree/sync.go": "5b10694b762480a84850afd04d67850103f52c47a7afd21428faea7a1c06cf03",
    "core/ghosttree/history.go": "a217b0c55b4ea96863a2faa21e6d569ba7f164185f0a9814f56d16c82368702a",
    "core/ghosttree/serve.go": "bc44c5c9277ed5ebfeffcab14c5bd17841f2bbedadee5d95d9a02eab3542245d",
    "core/ghosttree/sync_test.go": "644486851d3ae3e3a94ee7f4d1cb98029664612ba649b4cadf64745ffc2b04ff",
    "core/ghosttree/history_test.go": "f66b5edab249b0d4c391de62383db9c1c7bf24ad407c94df861360e1ca1e53c7",
    "core/ghosttree/sync_window_test.go": "b6d196b4c7d2ca8be80397ffe14cca16bd8f3796c2a4fe264ba255557ca9e03d",
    "core/rawdb/schema.go": "a078919b75e8b0679e5b329650d2e9a9c4fdd3f137df204aba33053a8deca193",
    "core/rawdb/accessors_ghosttree_history.go": "43609016c99e521812c3e6b6726545861b24e08c7ca9234faaa294e562827fac",
    "core/rawdb/accessors_ghosttree_markers.go": "ea33a51bf259e21437a9297e84719df90c470b00e24a1bac69c0aea96ab1bfaf",
    "core/rawdb/accessors_ghosttree_tags.go": "0a40fd913737b8485e53210f4aaa4baadb857b99ff45ca4fb41c58a06b798a8d",
}
TESTS = ("HistoryProjection", "SyncStopsBelowUnreadableBlock", "SyncRebuildsStaleHistory",
         "SyncResetCleansAfterInterruptedDeletion")


def extract(path, work):
    tool = work / "project"
    subprocess.run(["go", "build", "-p=1", "-o", tool, HERE / "project.go"], check=True,
                   env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
    rules = subprocess.check_output([tool, path])
    if rules != (HERE / "SyncRules.lean").read_bytes():
        raise SystemExit("History.Sync projection changed")
    (work / "SyncRules.lean").write_bytes(rules)

    # Change only scratch copies after checking the original file pins.
    changed = work / "changed"
    changed.mkdir()
    probe = work / "control.go"
    original = path.read_text()
    for old, new, reject in (
        ("old.number >= cur.number", "old.number > cur.number", False),
        ("span/historyWindow + 1", "span/historyWindow + 2", False),
        ("count == historyWindow", "count > historyWindow", False),
        ("first = fork + 1", "first = fork + 2", False),
        ("tip.number += width", "tip.number -= width", "unexpected assignment"),
        ("return writeErr", "return err", "missing ordered operation"),
        ("if err := flush(true);", "if err := flush(false);", "missing ordered operation"),
        ("return batch.Write()", "return nil", "missing ordered operation"),
        ("next := hints", "next := markerHints{}", "missing ordered operation"),
        ("recs, &next", "recs, &hints", "missing ordered operation"),
        ("hints = next", "hints = markerHints{}", "missing ordered operation"),
    ):
        if original.count(old) != 1:
            raise SystemExit(f"Expected one source control for {old}")
        probe.write_text(original.replace(old, new))
        result = subprocess.run([tool, probe], capture_output=True, check=False)
        if reject:
            if result.returncode == 0 or reject not in result.stderr.decode():
                raise SystemExit(f"Expected projection failure for {new}")
        elif result.returncode != 0 or result.stdout == rules:
            raise SystemExit(f"Expected changed rules for {new}")
        elif old == "old.number >= cur.number":
            (changed / "sync.go").write_bytes(probe.read_bytes())
            (changed / "SyncRules.lean").write_bytes(result.stdout)
    print("Checked the history projection and eleven source controls.", flush=True)


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the history mapping for {name}")
    work.mkdir()
    extract(node / "core/ghosttree/sync.go", work)
    target = node / "core/ghosttree/history_verify_test.go"
    if target.exists():
        raise SystemExit("History overlay path already exists")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "record_test.go")}}))
    rows = work / "Observed.lean"
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^Test(" + "|".join(TESTS) + ")$", "./core/ghosttree",
    ], cwd=node, text=True, check=False, stdout=subprocess.PIPE,
        env={**os.environ, "GHOST_SYNC_ROWS": str(rows)})
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for test in TESTS:
        if result.stdout.count(f"--- PASS: Test{test} (") != 1:
            raise SystemExit(f"Expected one pass for Test{test}")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Compiled history observations changed")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
