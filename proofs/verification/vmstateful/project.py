"""Recover the Ghost stateful call instructions and compare compiled account executions."""

from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
flow = runpy.run_path(str(HERE.parent / "vmflow/project.py"))
PINS = flow["PINS"]
MODULES = {**flow["MODULES"], "StatefulTable": HERE}


def build(node, work):
    sources = []
    for package, entry in (("vmstack", "stackProjection"), ("vmmemory", "memoryProjection"),
                           ("vmcalls", "callProjection"), ("vmflow", "flowProjection")):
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


def differences(work):
    return {name for name, root in MODULES.items()
            if (work / f"{name}.lean").read_bytes() != (root / f"{name}.lean").read_bytes()}


def controls(node, work, tool):
    changed = work / "modified"
    for name in PINS:
        dest = changed / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(node / name, dest)
    rates = "params/vars/protocol_params.go"
    vm = "core/vm/interpreter.go"
    eips = "core/vm/eips.go"
    host = "core/vm/evm.go"
    op = "core/vm/instructions.go"
    state = "core/state/statedb.go"
    obj = "core/state/state_object.go"
    journal = "core/state/journal.go"
    # Change projections used by the replay and test their observable
    # consequences separately, without importing a baseline theorem.
    variants = (
        (rates, "CallStipend           uint64 = 2300", "CallStipend           uint64 = 2301",
         "stipend", 1, "CallRules"),
        (op, "if err == nil || err == ErrExecutionReverted {", "if err == nil {",
         "output", 4, "CallRules"),
        (rates, "TxAccessListStorageKeyGas uint64 = 1900", "TxAccessListStorageKeyGas uint64 = 1901",
         "clear", 1, "StoreRules"),
        (rates, "SstoreSentryGasEIP2200            uint64 = 2300", "SstoreSentryGasEIP2200            uint64 = 2301",
         "sentry", 1, "StoreRules"),
    )
    guards = (
        (vm, "in.readOnly = false", "in.readOnly = true", "EVMInterpreter.Run"),
        (op, "if interpreter.readOnly {", "if !interpreter.readOnly {", "opSstore"),
        (eips, "if interpreter.readOnly {", "if !interpreter.readOnly {", "opTstore"),
        (op, "if interpreter.readOnly {", "if !interpreter.readOnly {", "makeLog"),
        (op, "scope.Contract.Gas += returnGas", "scope.Contract.Gas -= returnGas", "opCall"),
        (op, "interpreter.returnData = ret", "interpreter.returnData = nil", "opStaticCall"),
        (host, "evm.StateDB.RevertToSnapshot(snapshot)", "evm.StateDB.RevertToSnapshot(0)", "EVM.Call"),
        (host, "evm.StateDB.RevertToSnapshot(snapshot)", "evm.StateDB.RevertToSnapshot(0)", "EVM.StaticCall"),
        (host, "run(evm, contract, input, true)", "run(evm, contract, input, false)", "EVM.StaticCall"),
        ("core/evm.go", "db.AddBalance(recipient, amount)", "db.AddBalance(sender, amount)", "Transfer"),
        (state, "revision{id, s.journal.length()}", "revision{id, 0}", "StateDB.Snapshot"),
        (state, "s.validRevisions[:idx]", "s.validRevisions[:idx+1]", "StateDB.RevertToSnapshot"),
        (state, "stateObject.SetState(key, value)", "stateObject.SetState(value, key)", "StateDB.SetState"),
        (obj, "Sub(s.Balance(), amount)", "Add(s.Balance(), amount)", "stateObject.SubBalance"),
        (obj, "Add(s.Balance(), amount)", "Sub(s.Balance(), amount)", "stateObject.AddBalance"),
        (obj, "new(uint256.Int).Set(s.data.Balance)", "amount", "stateObject.SetBalance"),
        (obj, "prevalue: prev", "prevalue: value", "stateObject.SetState"),
        (obj, "s.dirtyStorage[key] = value", "s.dirtyStorage[value] = key", "stateObject.setState"),
        (journal, "i >= snapshot", "i > snapshot", "journal.revert"),
        (journal, "setBalance(ch.prev)", "setBalance(nil)", "balanceChange.revert"),
        (journal, "setState(ch.key, ch.prevalue)", "setState(ch.prevalue, ch.key)", "storageChange.revert"),
        (journal, "ch.key, ch.prevalue", "ch.key, ch.key", "transientStorageChange.revert"),
        (journal, "s.refund = ch.prev", "s.refund = 0", "refundChange.revert"),
        (journal, "s.logSize--", "s.logSize++", "addLogChange.revert"),
        (journal, "DeleteAddress(*ch.address)", "DeleteAddress(ch.address)", "accessListAddAccountChange.revert"),
        (journal, "DeleteSlot(*ch.address, *ch.slot)", "DeleteSlot(*ch.address, ch.slot)", "accessListAddSlotChange.revert"),
    )
    for name, old, new, label, count, module in variants + tuple((*g, 1, None) for g in guards):
        path = changed / name
        data = path.read_text()
        begin = 0
        if not module:
            if "." in label:
                receiver, method = label.split(".")
                marker = f"{receiver}) {method}("
            else:
                marker = f"func {label}("
            begin = data.index(marker)
        if data[begin:].count(old) < count:
            raise SystemExit(f"Missing control in {name}: {old}")
        path.write_text(data[:begin] + data[begin:].replace(old, new, count))
        dest = work / label if module else changed
        dest.mkdir(exist_ok=True)
        result = subprocess.run([tool, changed, dest], text=True, capture_output=True, check=False)
        path.write_text(data)
        if module:
            if result.returncode or differences(dest) != {module}:
                raise SystemExit(f"Check changed projection {label}: {result.stderr}")
        elif result.returncode == 0 or f"VM stack projection: {label}" not in result.stderr:
            raise SystemExit(f"Check changed source {label}: {result.stderr}")
    print(f"Checked {len(variants)} changed tables and {len(guards)} stateful call controls.")


def observe(node, work):
    files = {
        node / "core/zz_verified_flow_test.go": flow["HERE"] / "record_test.go",
        node / "core/zz_verified_stateful_test.go": HERE / "record_test.go",
    }
    if any(p.exists() for p in files):
        raise SystemExit("Existing stateful call overlay path")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(p): str(s) for p, s in files.items()}}))
    rows = work / "StatefulObserved.lean"
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^TestVMStatefulProjection$", "./core",
    ], cwd=node, env={**os.environ, "GHOST_VM_STATEFUL": str(rows)}, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestVMStatefulProjection (") != 1:
        raise SystemExit("Missing stateful call test")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Changed stateful call observations")


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review stateful call pin after a change to {name}")
    work.mkdir()
    tool = build(node, work)
    subprocess.run([tool, node, work], check=True)
    changed = differences(work)
    if changed:
        raise SystemExit(f"Changed stateful call projections {changed}")
    print(f"Checked {len(PINS)} pinned sources and {len(MODULES)} projections.")
    controls(node, work, tool)
    flow["prerequisites"](node, work)
    observe(node, work)


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
