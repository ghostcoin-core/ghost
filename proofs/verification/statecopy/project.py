"""Check and translate the selected state map operations. Record compiled histories."""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
STATE = "core/state/statedb.go"
OBJECT = "core/state/state_object.go"
BYTES = "common/bytes.go"
PINS = {
    STATE: "9f1abd2db785386899d9cabbbd3d2bd4a51001d1d63ed4c6fff6fb09f04812c8",
    OBJECT: "14dced452c9bbcdea8172acba4381a33b72c2be219d431c7dac51fd2e2b266e5",
    BYTES: "c537238baf74dc4a2953d8f5c8a5b3e9add255cddc6da1cc660aac309e1f7f7e",
}
# These supported changes must alter the generated program. check.py
# rechecks the corresponding theorems and witnesses for every change.
CHANGES = {
    "nil_slice": (BYTES, "if b == nil {\n\t\treturn nil", "if b == nil {\n\t\treturn []byte{}"),
    "empty_buffer": (BYTES, "copiedBytes = make([]byte, len(b))", "copiedBytes = make([]byte, 0)"),
    "accounts": (STATE, "copySet(s.accounts)", "make(map[common.Hash][]byte)"),
    "storages": (STATE, "copy2DSet(s.storages)", "make(map[common.Hash]map[common.Hash][]byte)"),
    "account_origins": (STATE, "copySet(s.accountsOrigin)", "make(map[common.Address][]byte)"),
    "slot_origins": (STATE, "copy2DSet(s.storagesOrigin)", "make(map[common.Address]map[common.Hash][]byte)"),
    "account_guard": (STATE, "ok := s.accountsOrigin[obj.address]; !ok", "ok := s.accountsOrigin[obj.address]; ok"),
    "slot_guard": (OBJECT, "ok := origin[khash]; !ok", "ok := origin[khash]; ok"),
}
UNSUPPORTED = [
    (BYTES, "copy(copiedBytes, b)", "copy(b, copiedBytes)"),
    (BYTES, "copy(copiedBytes, b)", "copiedBytes = b"),
    (BYTES, "if b == nil {\n\t\treturn nil", "if len(b) == 0 {\n\t\treturn nil"),
    (STATE, "copySet(s.accountsOrigin)", "copySet(state.accountsOrigin)"),
    (STATE, "copy2DSet(s.storagesOrigin)", "copy2DSet(state.storagesOrigin)"),
    (STATE, "copySet(s.accounts)", "s.accounts"),
    (STATE, "copy2DSet(s.storages)", "s.storages"),
    (STATE, "copied[key] = common.CopyBytes(val)", "copied[key] = val"),
    (STATE, "copied[addr][key] = common.CopyBytes(val)", "copied[addr][key] = val"),
    (STATE, "copied[addr] = make(map[common.Hash][]byte, len(subset))", "copied[addr] = subset"),
    (STATE, "for key, val := range subset", "for key, val := range copied[addr]"),
    (STATE, "state.accessList = s.accessList.Copy()", "state.accountsOrigin = nil"),
    (STATE, "s.accounts[obj.addrHash] = types.SlimAccountRLP(obj.data)", "s.accounts[obj.addrHash] = nil"),
    (STATE, "s.accountsOrigin[obj.address] = nil", "delete(s.accountsOrigin, obj.address)"),
    (STATE, "triestate.New(s.accountsOrigin, s.storagesOrigin, incomplete)",
     "triestate.New(s.accountsOrigin, nil, incomplete)"),
    (STATE, "Update(root, origin, block, nodes, set)", "Update(root, root, block, nodes, set)"),
    (OBJECT, "prev := s.originStorage[key]", "prev := value"),
    (OBJECT, "origin[khash] = nil", "delete(origin, khash)"),
    (OBJECT, "origin[khash] = b", "origin[key] = b"),
    (OBJECT, "storage[khash] = encoded", "storage[khash] = nil"),
    (OBJECT, "origin = s.db.storagesOrigin[s.address]", "origin = nil"),
]


def controls(work, root, extractor):
    def change(path, before, after):
        p = root / path
        original = p.read_text()
        if original.count(before) != 1:
            raise SystemExit(f"Expected unique state control: {before}")
        try:
            p.write_text(original.replace(before, after))
            return subprocess.run([extractor, root], text=True, capture_output=True, check=False)
        finally:
            p.write_text(original)

    for mutation in UNSUPPORTED:
        result = change(*mutation)
        if result.returncode != 1 or "unsupported state copy AST:" not in result.stderr:
            raise SystemExit(f"Unsupported form accepted or crashed: {mutation}")
    for name, mutation in CHANGES.items():
        result = change(*mutation)
        if result.returncode or result.stdout == (work / "CopyLayout.lean").read_text():
            raise SystemExit(f"Mutation not translated: {name}. {result.stderr}")
        output = work / name / "CopyLayout.lean"
        output.parent.mkdir(exist_ok=True)
        output.write_text(result.stdout)
    print(f"Rejected {len(UNSUPPORTED)} source changes and translated {len(CHANGES)} controls.")


def project(node, work):
    if work == HERE:
        raise SystemExit("Use an isolated state copy work directory")
    work.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        root = Path(tmp)
        for path, digest in PINS.items():
            src = node / path
            dest = root / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dest)
            if sha256(dest.read_bytes()).hexdigest() != digest:
                raise SystemExit(f"Review state copy changes to {path}")
        extractor = root / "extract"
        subprocess.run(["go", "build", "-o", extractor, HERE / "project.go"], check=True,
                       env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
        layout = work / "CopyLayout.lean"
        layout.write_bytes(subprocess.check_output([extractor, root]))
        if layout.read_bytes() != (HERE / layout.name).read_bytes():
            raise SystemExit("Changed state copy layout")
        controls(work, root, extractor)

    dest = node / "core/state/ghost_copy_trace_test.go"
    if dest.exists():
        raise SystemExit("State copy overlay already present")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(dest): str(HERE / "record_test.go")}}))
    rows = work / "CopyRows.lean"
    rows.unlink(missing_ok=True)
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-timeout=3m", "-overlay", overlay,
        "-run", "^TestCopyProjection$", "-v", "./core/state",
    ], cwd=node, env={**os.environ, "GHOST_COPY_ROWS": str(rows)}, stdout=subprocess.PIPE,
        text=True, check=True)
    print(result.stdout, end="", flush=True)
    if result.stdout.count("--- PASS: TestCopyProjection (") != 1:
        raise SystemExit("Expected one compiled state copy pass")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Changed state copy observations")


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
