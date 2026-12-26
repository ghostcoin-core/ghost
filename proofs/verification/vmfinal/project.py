"""Check ordered message execution, slot finalization and disk readback."""

from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE.parent / "vmsiblings/project.py"))
shared = prior["shared"]
state = runpy.run_path(str(HERE.parent / "statefinal/project.py"))
PINS = {**prior["PINS"], **state["PINS"]}


def build(node, work):
    sources = []
    for package, entry in (("vmstack", "stackProjection"), ("vmmemory", "memoryProjection"),
                           ("vmcalls", "callProjection"), ("vmflow", "flowProjection"),
                           ("vmstateful", "statefulProjection"), ("vmshared", "sharedProjection"),
                           ("vmrevisions", "revisionProjection"), ("vmsiblings", "siblingProjection")):
        source = (HERE.parent / package / "project.go").read_text()
        if source.count("func main() {") != 1:
            raise SystemExit(f"Review projection entry {entry}")
        dest = work / f"{entry}.go"
        dest.write_text(source.replace("func main() {", f"func {entry}() {{"))
        sources.append(dest)
    for source in (HERE.parent / "vmcalls/storage.go", HERE / "project.go"):
        dest = work / source.name
        shutil.copyfile(source, dest)
        sources.append(dest)
    tool = work / "project"
    subprocess.run(["go", "build", "-p=1", "-mod=readonly", "-o", tool, *sources],
                   cwd=node, check=True)
    return tool


def observe(node, work):
    # Reuse the exact same child program as the sibling projection.
    child = work / "child_test.go"
    source = (prior["HERE"] / "record_test.go").read_bytes()
    if sha256(source).hexdigest() != "f31b451fd734909503194fe9f5309ed6a92e832b1ce9ca8c98aa730ef75f88b0":
        raise SystemExit("Review the sibling child program")
    text = source.decode()
    child.write_text("package core\n\n" + text[text.index("func siblingCode("):text.index("func siblingCases(")])
    flow = shared["flow"]["HERE"] / "record_test.go"
    if sha256(flow.read_bytes()).hexdigest() != "b937544c1218478dd8703fb37ada18d5d7be07ac5c0f373a7f3fc593006770b1":
        raise SystemExit("Review the frame tracer")
    files = {
        node / "core/zz_verified_flow_test.go": flow,
        node / "core/zz_verified_child_test.go": child,
        node / "core/zz_verified_vmfinal_test.go": HERE / "record_test.go",
        node / "core/state/zz_verified_vmfinal.go": HERE / "probe.go",
    }
    if any(p.exists() for p in files):
        raise SystemExit("Existing storage observation overlay path")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(p): str(s) for p, s in files.items()}}))
    rows = work / "FinalObserved.lean"
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^TestVMFinalProjection$", "./core",
    ], cwd=node, env={**os.environ, "GHOST_VM_FINAL": str(rows)},
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestVMFinalProjection (") != 1:
        raise SystemExit("Missing storage observation test")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Changed storage observations")

def storage(node, work):
    # Reuse the existing Go-to-Lean storage projector and substitution tests.
    # Its independent signed call fixtures are outside this message profile.
    root = work / "storage"
    root.mkdir()
    tool = root / "project"
    subprocess.run(["go", "build", "-p=1", "-o", tool, state["HERE"] / "project.go"], check=True,
                   env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
    data = subprocess.check_output([tool, node])
    for content, name in zip(data.split(b"-- Next module\n"), state["MODULES"], strict=True):
        path = work / f"{name}.lean"
        if content != (state["HERE"] / path.name).read_bytes():
            raise SystemExit(f"Changed projection {name}")
        path.write_bytes(content)
    state["controls"](node, root, tool, data)


def controls(node, work, tool):
    changed = work / "modified"
    for name in PINS:
        dest = changed / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(node / name, dest)
    processor = "core/state_processor.go"
    obj = "core/state/state_object.go"
    db = "core/state/statedb.go"
    journal = "core/state/journal.go"
    guards = (
        (processor, "new(GasPool).AddGas(block.GasLimit())", "new(GasPool).AddGas(0)", "StateProcessor.Process"),
        (processor, "blockHash, tx, usedGas, vmenv)", "blockHash, tx, new(uint64), vmenv)", "StateProcessor.Process"),
        (processor, "return receipts, allLogs, *usedGas, nil", "return receipts, allLogs, 0, nil", "StateProcessor.Process"),
        (processor, "statedb.IntermediateRoot(eip161d)", "statedb.IntermediateRoot(false)", "applyTransaction"),
        ("core/vm/evm.go", "evm.StateDB = statedb", "evm.StateDB = nil", "EVM.Reset"),
        (db, "s.txIndex = ti", "s.txIndex = ti+1", "StateDB.SetTxContext"),
        (db, "return s.txIndex", "return 0", "StateDB.TxIndex"),
        (obj, "s.empty()", "!s.empty()", "stateObject.AddBalance"),
        (obj, "amount.IsZero()", "!amount.IsZero()", "stateObject.SubBalance"),
        (journal, "j.dirties[*addr]++", "j.dirties[*addr]--", "journal.append"),
        (journal, "j.dirties[*addr] == 0", "j.dirties[*addr] == 1", "journal.revert"),
        (journal, "return ch.account", "return nil", "storageChange.dirtied"),
        (journal, "return nil", "return ch.account", "transientStorageChange.dirtied"),
        (db, "range s.journal.dirties", "range s.stateObjects", "StateDB.Finalise"),
        (db, "s.stateObjectsPending[addr]", "s.stateObjectsDirty[addr]", "StateDB.Finalise"),
        (db, "s.refund = 0", "s.refund = 1", "StateDB.clearJournalAndRefund"),
        (db, "s.validRevisions[:0]", "s.validRevisions[:1]", "StateDB.clearJournalAndRefund"),
        (db, "len(s.stateObjectsPending) > 0", "len(s.stateObjectsPending) > 1", "StateDB.IntermediateRoot"),
    )
    for name, old, new, label in guards:
        path = changed / name
        data = path.read_text()
        marker = "func " + label + "(" if "." not in label else label.replace(".", ") ") + "("
        begin = data.index(marker)
        end = data.index("\n}", begin)
        if data[begin:end].count(old) != 1:
            raise SystemExit(f"Review {label} source control for {old}")
        path.write_text(data[:begin] + data[begin:].replace(old, new, 1))
        result = subprocess.run([tool, changed, changed], text=True, capture_output=True, check=False)
        path.write_text(data)
        if result.returncode == 0 or f"VM stack projection: {label}" not in result.stderr:
            raise SystemExit(f"Check changed source {label}: {result.stderr}")
    print(f"Checked {len(guards)} VM finalization source controls.")


def project(node, work):
    for pins in (prior["PINS"], state["PINS"]):
        for name, digest in pins.items():
            if sha256((node / name).read_bytes()).hexdigest() != digest:
                raise SystemExit(f"Review VM finalization after a change to {name}")
    work.mkdir()
    tool = build(node, work)
    subprocess.run([tool, node, work], check=True)
    changed = shared["differences"](work)
    if changed:
        raise SystemExit(f"Changed VM projections {changed}")
    storage(node, work)
    print(f"Checked {len(PINS)} pinned sources and {len(shared['MODULES'])+len(state['MODULES'])} projections.")
    shared["flow"]["prerequisites"](node, work)
    controls(node, work, tool)
    observe(node, work)


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
