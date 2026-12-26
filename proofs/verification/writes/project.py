"""Check the assigned storage recorded by the selected node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PINS = {
    "core/genesis.go": "87a684b8d960c35284d720921e3148b04b24a00d06f50b6a413736bee9f3b82f",
    "core/ghosttree/tree.go": "d973e9cc4cd93c1c2181ed9dd5082374c712b3af6f992e672a144839a46921e7",
    "core/ghosttree/lookupdigest.go": "a14407cc35b895b5d6339d59e4cb781d5f5f3cf41d7fdcf389defa8c03fc4bb9",
    "core/ghosttree/indexedset_paths_test.go": "b2107e57c92cd4b069ee0f85ba6ef03085b2ed6aec3bfb6a32c22a89927ff0c6",
    "core/ghosttree/indexedset_storage_test.go": "38b8c87e6334efbfaf971fb2598b3129316f2d6a45f8f0229b0cd171fad4d95e",
    "core/ghosttree/indexedset.go": "ef721ea46ed4b249c2b59f8f2fb54c4436db50bb9e89787eea2baad6b9fa632a",
    "core/ghosttree/lookup.go": "aabeee3101f4a43bd398147395cc05bc9d8fca862e240340ebac99dbbff64fcd",
    "core/ghosttree/markerset.go": "7327603487eb91d73ba91b8a0ed6d7d48eb0f1bd2cbecfa6ef3586e49a440aec",
    "core/ghostpriv/ghostpriv.go": "db4ff21d2b747360f52b8b16f7b30394457f537cc4899a758000b74ffcdd07cf",
    "core/ghostpriv/escrow.go": "38de2a909db3cf77d6a3b7b6c01b2328d7d8d48d0460935ecfb7658c13b37c14",
    "core/state_transition.go": "6255657bf74863885670a4217d1cd266d642a20076c617f056f6ff77cf707032",
    "core/types/tx_ghost_account.go": "4a708a70db2062081d11f96f961d9cca670131ebfd5d953b7cb950ccaae3e099",
    "core/vm/evm.go": "b7120a2b152501fd557ab7191aaf9a1875dfa5b6cd38e7e920322d9c23081587",
    "core/vm/evmc.go": "e12c3a68f7852b748f4ef44966d09260be97c191c2c6570593d163f72453a44f",
    "core/vm/contract.go": "fb00ea0cdc9f2a27d3149602e3fa9bee48092a98d0ca9ffaef881d23f33abe12",
    "core/vm/frozen_policy.go": "904f42a71413dfaf2772cd048096146c445cbef966282a352a825b8d59a72f54",
    "core/vm/frozen_policy_test.go": "feacd9438ebe26110c77f262a7c8a90382e7db7897513703d707c8a737ebe388",
    "core/vm/opcodes.go": "bf4601b9d06d093b3baefafb3ff9216f46f29c8dbd5280142581640f96d31a90",
    "core/vm/interpreter.go": "b21bc63a8c311f06af50af1f5f1c2c74eaa070767134907b05ee0feaacfdd79e",
    "core/vm/instructions.go": "133b3fd26eee6e388b5f676fb9be03bad3363c2e6e59ca69009a3099f091e3e4",
    "params/ghost/treeaccounts.go": "69466b2b47372e3d985b611ef03939086f36959d596433ca2094650ea5451922",
    "params/ghost/privaccounts.go": "cb2ebd85515b943d94d279374967e9681bd7201eb6fc810dc60e2bbf5132f9f7",
    "params/ghost/policy.go": "04c49d7dd0ec2dfd82eb4f0c818ae761353ffa787b7147852a6aeed7a34ca334",
}


def project_slots(node, work):
    original = (node / "core/ghosttree/indexedset.go").read_text()
    with TemporaryDirectory(dir=work) as tmp:
        tool = Path(tmp) / "slots"
        copy = Path(tmp) / "indexedset.go"
        subprocess.run(["go", "build", "-o", tool, HERE / "slots/project.go"], check=True,
                       env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})

        def extract(before=None, after=None, count=1):
            source = original
            if before is not None:
                if original.count(before) != count:
                    raise SystemExit(f"Stale slot control {before!r}")
                source = original.replace(before, after)
            copy.write_text(source)
            return subprocess.run([tool, copy], capture_output=True, check=False)

        result = extract()
        result.check_returncode()
        if result.stdout != (HERE / "SlotLayout.lean").read_bytes():
            raise SystemExit("Indexed slot selection changed")
        (work / "SlotLayout.lean").write_bytes(result.stdout)

        # Re-project edited copies after the pin check. Unsupported operations
        # must be rejected by the AST reader itself.
        unsupported = (
            ("sp.firstNodes[level][i] =", "sp.firstNodes[level][0] ="),
            ("sp.branchSlot(uint64(id), byte(field))", "sp.branchSlot(uint64(id), byte(0))"),
            ("sp.rootSlot = K(sp.slotTag, []byte{keyIndexRoot})",
             "sp.rootSlot = K(sp.slotTag, []byte{keyCount})"),
            ("return s.sp.firstBranches[id][field]", "return s.sp.firstBranches[id][0]"),
            ("return s.sp.nodeSlot(level, i)", "return s.sp.nodeSlot(level, i+1)"),
            ("return s.sp.branchSlot(id, field)", "return s.sp.branchSlot(id, field+1)"),
            ("s.writes == nil", "s.writes != nil"),
            ("s.order = append(s.order, key)", "s.order = []common.Hash{key}"),
            ("s.writes[key] = value", "s.writes[key] = key"),
            ("path := short[:0]", "path := short[:1]", 2),
            ("len(path) == 256", "len(path) == 255", 2),
            ("dir: dir, at: refAt", "dir: 1-dir, at: refAt"),
            ("crit: crit, dir: dir}", "crit: crit, dir: 1-dir}"),
            ("return pos << 1", "return pos << 2"),
            ("return id<<1 | 1", "return id<<1 | 0"),
            ("word(sub))", "word(at))"),
        )
        for edit in unsupported:
            bad = extract(*edit)
            if bad.returncode != 1 or not bad.stderr.startswith(b"unsupported slot AST:"):
                raise SystemExit(f"Expected slot projector rejection for {edit}: {bad.stderr}")
        print(f"Rejected {len(unsupported)} unsupported slot source changes.")

        # These variants are translatable. check.py tests whether the matching
        # theorem and a concrete witness both fail for each changed layout.
        translated = (
            ("pair", "[MarkerSetDepth + 1][2]common.Hash", "[MarkerSetDepth + 1][1]common.Hash"),
            ("top", "uint(level) <= MarkerSetDepth", "uint(level) < MarkerSetDepth"),
            ("branch", "id < uint64(len(s.sp.firstBranches))",
             "id <= uint64(len(s.sp.firstBranches))"),
            ("rows", "[16][3]common.Hash", "[8][3]common.Hash"),
            ("leaf", "keyLeaf      = 1", "keyLeaf      = 5"),
            ("count", "2*MarkerSetDepth + 1 + 4 + 2 + 1 + 4", "2*MarkerSetDepth + 1 + 4 + 2 + 1 + 3"),
            ("trail", "var short [16]critStep", "var short [8]critStep", 2),
            ("field", "leafExtra     = 3", "leafExtra     = 4"),
        )
        for name, *edit in translated:
            changed = extract(*edit)
            changed.check_returncode()
            (work / name).mkdir()
            (work / name / "SlotLayout.lean").write_bytes(changed.stdout)


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the storage assignment mapping for {name}")
    work.mkdir()
    project_slots(node, work)
    layout = work / "WriteLayout.lean"
    with layout.open("wb") as out:
        subprocess.run(["go", "run", HERE / "project.go", node], check=True,
                       env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"}, stdout=out)
    if layout.read_bytes() != (HERE / layout.name).read_bytes():
        raise SystemExit("Storage inventory or address layout changed")
    # Compare the compiled pair with the single-path reference at every
    # possible fork, including all four set layouts.
    tests = ("TestIndexedPathOrder", "TestIndexedPathPositionBound", "TestIndexedSlotBytes",
             "TestIndexedSlotValuesFollowState", "TestIndexedLongLookupPath")
    checked = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-v",
        "-run", "^(" + "|".join(tests) + ")$", "./core/ghosttree"
    ], cwd=node, stdout=subprocess.PIPE, text=True, check=False)
    print(checked.stdout, end="", flush=True)
    checked.check_returncode()
    for name in tests:
        if checked.stdout.count(f"--- PASS: {name} (") != 1:
            raise SystemExit(f"Expected exactly one {name} test")
    overlay = work / "overlay.json"
    dst = node / "core/vm/writes_record_test.go"
    overlay.write_text(json.dumps({"Replace": {str(dst): str(HERE / "record_test.go")}}))
    rows = work / "StorageRows.lean"
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^TestStorageFrames$", "./core/vm"
    ], cwd=node, env={**os.environ, "GHOST_STORES_RECORD": str(rows)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestStorageFrames (") != 1:
        raise SystemExit("Expected exactly one storage assignment test")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("VM storage observations changed")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
