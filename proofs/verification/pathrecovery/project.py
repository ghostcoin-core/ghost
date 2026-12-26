"""Regenerate path history rules and the disk-backed observation."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "triedb/pathdb/history.go": "3b8ccf184536a78927b38a7126750f147f51fecd17e1df3ff290c1be8e59d4cb",
    "triedb/pathdb/database.go": "f81beba86169395e86041e60f3e4a012a287a1cf160d73d8f76708a410bbf94b",
    "triedb/pathdb/disklayer.go": "9fd9c6c94422f3d9eaa4ca0a2d7bb675bf06021f38546fdc2e4191e72e9caef3",
    "triedb/pathdb/difflayer.go": "8855a8ac4637e21a9231cfda2b4e524dcc180e4b2a056eb5e9dd7eaa91a3cacc",
    "triedb/pathdb/nodebuffer.go": "c7e0f33c81780f798d69eec560111e94503c9f89f8a4168a7a2bb066c781a593",
    "trie/triestate/state.go": "fa390509e70b2a39939e3ff690fa487fe2d281bb5b6544f8466de63e1944066c",
    "core/rawdb/accessors_state.go": "d3418bef7787a4ac11c3b2a74583aabcd1741d33020c4988e17b7fb6435f14eb",
    "core/types/state_account.go": "1300c376b6e282fe720f55c4ca54ce27bc832736b9265e48cc11fc32e168b6b3",
    "common/types.go": "3668b91bd6ba0fff1e099a9a7af0437f36d37d003744507e2fab0dacafe8de22",
    "common/bytes.go": "c537238baf74dc4a2953d8f5c8a5b3e9add255cddc6da1cc660aac309e1f7f7e",
    "triedb/database.go": "78026f53f6f5f50065dc893760f32f5def23a889f0107a451ad64f44e9feac8a",
    "trie/trienode/node.go": "5421ecab4bb00dabbf9e75f663a6af4886b4776c79b2620124b5a7bb99967492",
    "triedb/pathdb/layertree.go": "cdd987b5f5378a0fb5caaadbe510a986cc50d0998f76ecd21f85375953bcd706",
    "core/rawdb/ancient_scheme.go": "d95471576f7dcb62e8eddd9df9798c2c7304932b5edc6edec336087fe8e3e547",
    "trie/trie_reader.go": "661b130380e83f9b48112640129d90db78911bfbab345a32d9b0d2c93d4ee946",
}
MODULES = ("HistoryWire", "HistoryLayout", "DeltaRules", "RecoveryRules")


def controls(node, work, tool, baseline):
    changed = work / "modified"
    for name in PINS:
        target = changed / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes((node / name).read_bytes())
    history = "triedb/pathdb/history.go"
    db = "triedb/pathdb/database.go"
    disk = "triedb/pathdb/disklayer.go"
    apply = "trie/triestate/state.go"
    raw = "core/rawdb/accessors_state.go"
    edits = (
        (history, "common.AddressLength + 13", "common.AddressLength + 14", None),
        (history, "common.HashLength + 5 ", "common.HashLength + 6 ", None),
        (history, "9 + 2*common.HashLength", "8 + 2*common.HashLength", None),
        (history, "stateHistoryVersion = uint8(0)", "stateHistoryVersion = uint8(1)", None),
        (history, "buf[common.AddressLength+5:], i.storageOffset", "buf[common.AddressLength+5:], i.offset",
         "accountIndex.encode"),
        (history, "i.offset = binary.BigEndian.Uint32(blob[common.HashLength+1:])",
         "i.offset = binary.BigEndian.Uint32(blob[common.HashLength+2:])", "slotIndex.decode"),
        (history, "slices.SortFunc(slist, common.Hash.Cmp)", "slices.SortFunc(slist, nil)", "newHistory"),
        (history, "slotNumber += uint32(len(slots))", "slotNumber -= uint32(len(slots))", "history.encode"),
        (history, "uint32(len(storageData))", "uint32(len(accountData))", "history.encode"),
        (history, "index.address.Bytes()) >= 0", "index.address.Bytes()) > 0", None),
        (history, "index.hash.Bytes()) >= 0", "index.hash.Bytes()) > 0", None),
        (history, "index.offset != r.lastAccountRead", "index.offset == r.lastAccountRead", None),
        (history, "start != r.lastSlotIndexRead", "start == r.lastSlotIndexRead", None),
        (history, "index.offset != r.lastSlotDataRead", "index.offset == r.lastSlotDataRead", None),
        (history, "r.lastSlotIndexRead = end", "r.lastSlotIndexRead = start", "decoder.readStorage"),
        (history, "r.lastAccountRead = last", "r.lastAccountRead = index.offset", "decoder.readAccount"),
        (history, "len(r.accountIndexes) == 0", "len(r.accountIndexes) > 0", "decoder.verify"),
        (history, "rawdb.ReadStateStorageIndex(freezer, id)", "rawdb.ReadStateAccountIndex(freezer, id)", "readHistory"),
        (history, "if number > 10000 {\n\t\t\tnumber = 10000", "if number > 9999 {\n\t\t\tnumber = 9999", None),
        (history, "start += uint64(len(blobs))", "start -= uint64(len(blobs))", "checkHistories"),
        (history, "ohead < nhead", "ohead <= nhead", None),
        (history, "nhead < otail", "nhead <= otail", None),
        (history, "freezer.TruncateHead(nhead)", "freezer.TruncateHead(ohead)", "truncateFromHead"),
        (raw, "op.AppendRaw(stateHistoryStorageIndex, id-1", "op.AppendRaw(stateHistoryStorageIndex, id", "WriteStateHistory"),
        (apply, "if len(account) == 0", "if len(account) != 0", None),
        (apply, "if len(val) == 0", "if len(val) != 0", None),
        (apply, "if len(val) != 0", "if len(val) == 0", None),
        (apply, "if root != prev.Root", "if root == prev.Root", None),
        (apply, "if root != prevRoot", "if root == prevRoot", None),
        (apply, "if root != types.EmptyRootHash", "if root == types.EmptyRootHash", None),
        (apply, "loader.OpenTrie(postRoot)", "loader.OpenTrie(prevRoot)", "Apply"),
        (apply, "st.Update(key.Bytes(), val)", "st.Update(key.Bytes(), nil)", "updateAccount"),
        (apply, "ctx.accountTrie.Delete(addrHash.Bytes())", "ctx.accountTrie.Delete(nil)", "deleteAccount"),
        (disk, "h.meta.root != dl.rootHash()", "h.meta.root == dl.rootHash()", None),
        (disk, "if dl.id == 0 {\n\t\treturn nil, fmt.Errorf", "if dl.id != 0 {\n\t\treturn nil, fmt.Errorf", None),
        (disk, "triestate.Apply(h.meta.parent, h.meta.root", "triestate.Apply(h.meta.root, h.meta.parent", "diskLayer.revert"),
        (disk, "newDiskLayer(h.meta.parent, dl.id-1", "newDiskLayer(h.meta.parent, dl.id+1", "diskLayer.revert"),
        (db, "m.parent != parent", "m.parent == parent", None),
        (db, "*id >= dl.stateID()", "*id > dl.stateID()", None),
        (db, "len(m.incomplete) > 0", "len(m.incomplete) == 0", "Database.Recoverable"),
        (db, "readHistory(db.freezer, dl.stateID())", "readHistory(db.freezer, dl.stateID()-1)", "Database.Recover"),
    )
    for i, (path, before, after, guard) in enumerate(edits):
        source = changed / path
        data = source.read_text()
        if data.count(before) != 1:
            raise SystemExit(f"Review path control {before}")
        source.write_text(data.replace(before, after))
        result = subprocess.run([tool, changed], capture_output=True, check=False)
        source.write_text(data)
        if guard:
            if result.returncode == 0 or f"path projection: {guard}".encode() not in result.stderr:
                raise SystemExit(f"Expected {guard} guard for {before}")
        elif result.returncode != 0 or result.stdout == baseline:
            raise SystemExit(f"Expected changed path projection for {before}")
        if i == 0:
            (changed / "HistoryWire.lean").write_bytes(result.stdout.split(b"-- Next module\n")[0])
    print(f"Checked {len(edits)} changes to the path history implementation.")


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the history projection for {name}")
    work.mkdir()
    tool = work / "project"
    subprocess.run(["go", "build", "-p=1", "-o", tool, HERE / "project.go"], check=True,
                   env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
    data = subprocess.check_output([tool, node])
    for content, name in zip(data.split(b"-- Next module\n"), MODULES, strict=True):
        path = work / f"{name}.lean"
        if content != (HERE / path.name).read_bytes():
            raise SystemExit(f"Review generated {name} projection")
        path.write_bytes(content)
    controls(node, work, tool, data)

    mapping = {}
    for target, source in (
        ("history_projection_test.go", "record_test.go"),
        ("history_actual_test.go", "record_disk_test.go"),
    ):
        path = node / "triedb/pathdb" / target
        if path.exists():
            raise SystemExit(f"Overlay path already exists: {target}")
        mapping[str(path)] = str(HERE / source)
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": mapping}))
    out = work / "HistoryObserved.lean"
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^TestPathHistoryDisk$", "./triedb/pathdb",
    ], cwd=node, text=True, check=False, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        env={**os.environ, "HISTORY_TRIAL": str(out)})
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestPathHistoryDisk (") != 1:
        raise SystemExit("Expected one path history recovery test")
    if out.read_bytes() != (HERE / out.name).read_bytes():
        raise SystemExit("Path history observations changed")


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
