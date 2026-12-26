"""Generate storage rules and record the real node's observable results."""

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
    "core/state/database.go": "b824c69d162a505367fcfb5185ba498961b81ea3cf7f77f8cfb58e32d9847b57",
    "core/state/snapshot/snapshot.go": "627509425f93c6b4519b8be09868d0f78752b57ffc6cec92c4d7e06f51f5699b",
    "core/state_processor.go": "afbd94b0219c572922f127ee02950ba4d5a9f0a2c00c53a5939a0a3643806b34",
    "core/state_transition.go": "6255657bf74863885670a4217d1cd266d642a20076c617f056f6ff77cf707032",
    "core/vm/instructions.go": "133b3fd26eee6e388b5f676fb9be03bad3363c2e6e59ca69009a3099f091e3e4",
    "core/vm/evm.go": "b7120a2b152501fd557ab7191aaf9a1875dfa5b6cd38e7e920322d9c23081587",
    "core/ghost_account_tx_test.go": "b50731e38885d0848e823d750fab3badfe5e5810cb2173cea415345f342401e0",
    "common/bytes.go": "c537238baf74dc4a2953d8f5c8a5b3e9add255cddc6da1cc660aac309e1f7f7e",
    "common/types.go": "3668b91bd6ba0fff1e099a9a7af0437f36d37d003744507e2fab0dacafe8de22",
    "trie/secure_trie.go": "98b6eaa7c5b2f62efbe29c5749fb91a9062c128d1b2db05854ce502c081bd036",
    "triedb/database.go": "78026f53f6f5f50065dc893760f32f5def23a889f0107a451ad64f44e9feac8a",
    "rlp/encbuffer.go": "45ceb20f20c5e3a177d51abc1362ca6e1434613d0b62580c59e46fb64ab978e4",
    "rlp/encode.go": "708d0ef18a8a5af63a973d23928cef63074b0fa4efb07c06d0618b81b6c9fc27",
    "rlp/raw.go": "3523b9b9f24a458e6f2cac148c70ea9e329c0a8c0c320627be9f3649d69a4738",
    "core/vm/logger.go": "2329786af402f64373f841dbad0f927b195a9a9322c4e8ccd08b3c8551bd8e34",
    "core/vm/interpreter.go": "b21bc63a8c311f06af50af1f5f1c2c74eaa070767134907b05ee0feaacfdd79e",
    "core/vm/stack.go": "33b6f04bd59cdf1b7a9a7299f9708525c65e9709c7793496ebadc3df2863ef24",
    "core/types/tx_ghost_account.go": "4a708a70db2062081d11f96f961d9cca670131ebfd5d953b7cb950ccaae3e099",
    "params/ghost/testnet.go": "dac348cfb964872a8dc7d06ecb41575e46bfb86016e404db931f4d3214e16ef8",
    "params/ghost/internalnet.go": "dd60ebf403086820fbe6f6fd5cb9c76841882a27916151033af0de83b6fa732f",
    "core/vm/interface.go": "bc093b2b68af88a161b7a233451b92dde461a3cf97016e501dfd1d49e11c5685",
    "core/vm/gas_table.go": "bf4ef2e04949d028b5ecaa8df0e1a210b11ad9e19298cfeb807837cf4ce29f47",
    "core/vm/operations_acl.go": "73c8c8012af563845332169536aec08f3375b6be3048d888e754854508a44faa",
}
MODULES = ("SlotRules", "StateRules", "ByteRules")
OUTPUTS = {"SLOT_FRAMES": "StateObserved", "SLOT_CALLS": "StateExecuted", "SLOT_WIRE": "StateWireData"}
TESTS = ("StateFinalTrace", "StateFinalCalls")


def controls(node, work, tool, baseline):
    # Change only private copies, after verifying all input digests. A
    # changed expression must alter the projection, or fail its named guard.
    changed = work / "modified"
    for name in PINS:
        target = changed / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes((node / name).read_bytes())
    obj = "core/state/state_object.go"
    db = "core/state/statedb.go"
    journal = "core/state/journal.go"
    edits = (
        (obj, "if prev == value {", "if prev != value {", None),
        (obj, "pending := s.pendingStorage[key]", "pending := s.originStorage[key]", None),
        (obj, "cached := s.originStorage[key]", "cached := s.pendingStorage[key]", None),
        (obj, "s.db.stateObjectsDestruct[s.address]; destructed", "s.db.stateObjectsDestruct[s.address]; !destructed", None),
        (obj, "value == s.originStorage[key]", "value != s.originStorage[key]", None),
        (obj, "if (value == common.Hash{})", "if (value != common.Hash{})", None),
        (obj, "origin[khash]; !ok", "origin[khash]; ok", None),
        (obj, "s.db.snap == nil || err != nil", "s.db.snap == nil && err != nil", "stateObject.GetCommittedState"),
        (obj, "prevalue: prev,", "prevalue: value,", "stateObject.SetState"),
        (obj, "s.dirtyStorage[key] = value", "s.dirtyStorage[key] = key", "stateObject.setState"),
        (obj, "s.pendingStorage[key] = value", "s.pendingStorage[key] = key", "stateObject.finalise"),
        (obj, "s.finalise(false)", "s.finalise(true)", "stateObject.updateTrie"),
        (obj, "storage[khash] = encoded", "storage[khash] = nil", "stateObject.updateTrie"),
        (obj, "s.pendingStorage = make(Storage)", "s.pendingStorage = nil", "stateObject.updateTrie"),
        (journal, "i >= snapshot; i--", "i > snapshot; i--", "journal.revert"),
        (journal, "j.dirties[*addr]--", "j.dirties[*addr]++", "journal.revert"),
        (journal, "setState(ch.key, ch.prevalue)", "setState(ch.key, ch.key)", "storageChange.revert"),
        (journal, "s.storagesOrigin[ch.prev.address] = ch.prevStorageOrigin",
         "s.storagesOrigin[ch.prev.address] = nil", "resetObjectChange.revert"),
        (db, "if prev == nil {\n\t\ts.journal.append", "if prev != nil {\n\t\ts.journal.append", None),
        (db, "obj.selfDestructed || (deleteEmptyObjects", "obj.selfDestructed && (deleteEmptyObjects", None),
        (db, "obj := s.stateObjects[addr]; !obj.deleted", "obj := s.stateObjects[addr]; obj.deleted", None),
        (db, "if aborted {\n\t\t\tincomplete", "if !aborted {\n\t\t\tincomplete", None),
        (db, "s.storagesOrigin[addr][key] = val", "s.storagesOrigin[addr][key] = nil", "StateDB.handleDestruction"),
        (db, "copySet(s.accountsOrigin)", "copySet(s.accounts)", "StateDB.Copy"),
        (db, "copy2DSet(s.storagesOrigin)", "copy2DSet(s.storages)", "StateDB.Copy"),
        (db, "s.handleDestruction(nodes)", "s.handleDestruction(nil)", "StateDB.Commit"),
        (db, "s.db.TrieDB().Update(root, origin, block", "s.db.TrieDB().Update(origin, root, block", "StateDB.Commit"),
        ("core/state_processor.go", "config.GetEIP658Transition, blockNumber) {\n\t\tstatedb.Finalise(eip161d)",
         "config.GetEIP658Transition, blockNumber) {\n\t\tstatedb.Finalise(false)", "applyTransaction"),
        ("core/vm/instructions.go", "loc.Bytes32(), val.Bytes32()", "val.Bytes32(), loc.Bytes32()", "opSstore"),
        ("trie/secure_trie.go", "t.trie.Update(hk, v)", "t.trie.Update(hk, value)", "StateTrie.UpdateStorage"),
        ("common/types.go", "HashLength = 32", "HashLength = 31", None),
        ("common/bytes.go", "if s[idx] != 0 {", "if s[idx] == 0 {", "TrimLeftZeroes"),
        ("rlp/encbuffer.go", "b[0] <= 0x7F", "b[0] <= 0x7E", None),
        ("rlp/encbuffer.go", "0x80+byte(size)", "0x81+byte(size)", None),
        ("rlp/raw.go", "case b < 0x80:", "case b < 0x81:", None),
        ("rlp/raw.go", "case b < 0xB8:", "case b < 0xB7:", None),
    )
    for i, (path, before, after, guard) in enumerate(edits):
        source = changed / path
        data = source.read_text()
        if data.count(before) != 1:
            raise SystemExit(f"Review storage control {before}")
        source.write_text(data.replace(before, after))
        result = subprocess.run([tool, changed], capture_output=True, check=False)
        source.write_text(data)
        if guard:
            if result.returncode == 0 or f"state projection: {guard}".encode() not in result.stderr:
                raise SystemExit(f"Expected {guard} guard for {before}")
        elif result.returncode != 0 or result.stdout == baseline:
            raise SystemExit(f"Expected a new projection for {before}")
        if i == 0:
            (changed / "SlotRules.lean").write_bytes(result.stdout.split(b"-- Next module\n")[0])
    print(f"Checked {len(edits)} changes to Go storage semantics and control flow.")


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the StateDB projection for {name}")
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
        ("core/state/state_final_trace_test.go", "record_test.go"),
        ("core/state_final_calls_test.go", "record_call_test.go"),
    ):
        if (node / target).exists():
            raise SystemExit(f"Overlay path already exists: {target}")
        mapping[str(node / target)] = str(HERE / source)
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": mapping}))
    paths = {var: work / f"{name}.lean" for var, name in OUTPUTS.items()}
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^Test(" + "|".join(TESTS) + ")$", "./core/state", "./core",
    ], cwd=node, text=True, check=False, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        env={**os.environ, **{k: str(v) for k, v in paths.items()}})
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for test in TESTS:
        if result.stdout.count(f"--- PASS: Test{test} (") != 1:
            raise SystemExit(f"Expected one pass for Test{test}")
    for path in paths.values():
        if path.read_bytes() != (HERE / path.name).read_bytes():
            raise SystemExit(f"Compiled observations changed in {path.name}")


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
