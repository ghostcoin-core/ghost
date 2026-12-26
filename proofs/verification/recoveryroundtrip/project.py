"""Check the state-to-history handoff and replay a compiled copied-state recovery."""

from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
STATE = "core/state/statedb.go"
OBJECT = "core/state/state_object.go"
HISTORY = "triedb/pathdb/history.go"
HANDOFF = (
    STATE, OBJECT, "trie/triestate/state.go", "triedb/database.go", "triedb/pathdb/database.go",
    "triedb/pathdb/layertree.go", "triedb/pathdb/difflayer.go", "triedb/pathdb/disklayer.go", HISTORY,
)


def checked_sources(node):
    pins = {}
    for sibling in ("statefinal", "statecopy", "pathrecovery"):
        for name, digest in runpy.run_path(str(HERE.parent / sibling / "project.py"))["PINS"].items():
            if pins.setdefault(name, digest) != digest:
                raise SystemExit(f"Sibling digests disagree for {name}")
    for name, digest in pins.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the copied-state projection for {name}")
    if set(HANDOFF) - pins.keys():
        raise SystemExit("Commit projection includes an unchecked source")
    print(f"Verified {len(pins)} distinct source digests from the three prerequisite projections.")


def controls(node, work, tool, baseline):
    changed = work / "modified"
    for name in HANDOFF:
        target = changed / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes((node / name).read_bytes())
    branch = "\n\t\tif _, exist := state.stateObjects[addr]; !exist {"
    edits = (
        (OBJECT, "obj.originStorage = s.originStorage.Copy()",
         "obj.originStorage = s.pendingStorage.Copy()", "cache"),
        (OBJECT, "cpy[key] = value", "cpy[key] = common.Hash{}", None),
        (STATE, "for addr := range s.stateObjectsDirty {" + branch,
         "for addr := range s.stateObjectsPending {" + branch, None),
        (STATE, "triestate.New(s.accountsOrigin,", "triestate.New(nil,", "accounts"),
        (STATE, "s.storagesOrigin, incomplete)", "nil, incomplete)", "slots"),
        (STATE, "if root != origin {", "if root == origin {", None),
        (STATE, "Update(root, origin, block, nodes, set)", "Update(origin, root, block, nodes, set)", None),
        ("trie/triestate/state.go", "Accounts:   accounts,", "Accounts:   nil,", None),
        ("trie/triestate/state.go", "Storages:   storages,", "Storages:   nil,", None),
        ("triedb/database.go", "db.backend.Update(root, parent, block, nodes, states)",
         "db.backend.Update(root, parent, block, nodes, nil)", None),
        ("triedb/pathdb/database.go", "db.tree.add(root, parentRoot, block, nodes, states)",
         "db.tree.add(root, parentRoot, block, nodes, nil)", None),
        ("triedb/pathdb/layertree.go", "parent.stateID()+1, block", "parent.stateID()+2, block", None),
        ("triedb/pathdb/difflayer.go", "states: states,", "states: nil,", None),
        ("triedb/pathdb/disklayer.go", "writeHistory(dl.db.freezer, bottom)",
         "writeHistory(dl.db.freezer, nil)", None),
        (HISTORY, "newHistory(dl.rootHash(), dl.parentLayer().rootHash(),",
         "newHistory(dl.parentLayer().rootHash(), dl.rootHash(),", None),
        (HISTORY, "accountIndex, storageIndex, accountData, storageData)",
         "storageIndex, accountIndex, accountData, storageData)", None),
    )
    for name, old, new, variant in edits:
        path = changed / name
        body = path.read_text()
        if body.count(old) != 1:
            raise SystemExit(f"Review changed-source control for {name} {old}")
        path.write_text(body.replace(old, new))
        result = subprocess.run([tool, changed], text=True, capture_output=True, check=False)
        path.write_text(body)
        if variant:
            if result.returncode != 0 or result.stdout == baseline:
                raise SystemExit(f"Expected different projected {variant} handoff\n{result.stderr}")
            root = work / variant
            root.mkdir()
            (root / "CommitRules.lean").write_text(result.stdout)
        elif result.returncode == 0 or f"commit projection: {name} " not in result.stderr:
            raise SystemExit(f"Unexpected result for changed {old}\n{result.stderr}")
    print(f"Checked {len(edits)} altered commit paths, including three changed map projections.")


def project(node, work):
    checked_sources(node)
    work.mkdir()
    tool = work / "project"
    subprocess.run(["go", "build", "-p=1", "-mod=readonly", "-o", tool, HERE / "project.go"],
                   cwd=node, check=True)
    output = subprocess.check_output([tool, node], text=True)
    source = work / "CommitRules.lean"
    source.write_text(output)
    if source.read_bytes() != (HERE / source.name).read_bytes():
        raise SystemExit("Review changed commit handoff")
    controls(node, work, tool, output)

    target = node / "core/state/ghost_recovery_roundtrip_test.go"
    if target.exists():
        raise SystemExit("Existing recovery test would conflict with the overlay")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "record_test.go")}}))
    fixture = work / "RoundObserved.lean"
    fixture.unlink(missing_ok=True)
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-run", "^TestStateRecoveryRoundTrip$", "-v", "./core/state",
    ], cwd=node, env={**os.environ, "GHOST_ROUND_TRIP": str(fixture)},
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestStateRecoveryRoundTrip (") != 1:
        raise SystemExit("Expected one compiled round trip")
    if fixture.read_bytes() != (HERE / fixture.name).read_bytes():
        raise SystemExit("Review changed round trip evidence")


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
