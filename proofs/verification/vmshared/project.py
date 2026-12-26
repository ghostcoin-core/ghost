"""Recover the Ghost shared execution contexts and compare compiled account executions."""

from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE.parent / "vmstateful/project.py"))
flow = prior["flow"]
PINS = flow["PINS"]
MODULES = {**prior["MODULES"], "SharedTable": HERE}


def build(node, work):
    sources = []
    for package, entry in (("vmstack", "stackProjection"), ("vmmemory", "memoryProjection"),
                           ("vmcalls", "callProjection"), ("vmflow", "flowProjection"),
                           ("vmstateful", "statefulProjection")):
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
    contract = "core/vm/contract.go"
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
        (host, "AccountRef(caller.Address())", "AccountRef(addr)", "EVM.CallCode"),
        (host, "AccountRef(caller.Address())", "AccountRef(addr)", "EVM.DelegateCall"),
        (host, "caller.Address(), value)", "addr, value)", "EVM.CallCode"),
        (host, "value.ToBig())", "nil)", "EVM.CallCode"),
        (host, "parent.value.ToBig()", "nil", "EVM.DelegateCall"),
        (host, "caller.Address(), addr, input, gas,", "caller.Address(), caller.Address(), input, gas,", "EVM.DelegateCall"),
        (host, "startGas-gas, err", "startGas, err", "EVM.CallCode"),
        (host, "evm.StateDB.RevertToSnapshot(snapshot)", "evm.StateDB.RevertToSnapshot(0)", "EVM.CallCode"),
        (host, "evm.StateDB.RevertToSnapshot(snapshot)", "evm.StateDB.RevertToSnapshot(0)", "EVM.DelegateCall"),
        (contract, "c.CallerAddress = parent.CallerAddress", "c.CallerAddress = parent.Address()", "Contract.AsDelegate"),
        (contract, "c.value = parent.value", "c.value = nil", "Contract.AsDelegate"),
        (contract, "c.CodeAddr = addr", "c.CodeAddr = nil", "Contract.SetCallCode"),
        (contract, "return c.value", "return nil", "Contract.Value"),
        (op, "gas += vars.CallStipend", "gas -= vars.CallStipend", "opCallCode"),
        (op, "scope.Contract.Gas += returnGas", "scope.Contract.Gas -= returnGas", "opDelegateCall"),
        (op, "interpreter.returnData = ret", "interpreter.returnData = nil", "opCallCode"),
        (op, "scope.Contract.Address()", "scope.Contract.Caller()", "opSload"),
        (op, "scope.Contract.Address()", "scope.Contract.Caller()", "makeLog"),
        (state, "return stateObject.GetState(hash)", "return stateObject.GetCommittedState(hash)", "StateDB.GetState"),
        (state, "return stateObject.GetCommittedState(hash)", "return stateObject.GetState(hash)", "StateDB.GetCommittedState"),
        (state, "return stateObject.Code()", "return nil", "StateDB.GetCode"),
        (state, "return s.refund", "return 0", "StateDB.GetRefund"),
        (state, "s.transientStorage.Get(addr, key)", "common.Hash{}", "StateDB.GetTransientState"),
        (state, "s.accessList.Contains(addr, slot)", "false, false", "StateDB.SlotInAccessList"),
        (state, "s.accessList.ContainsAddress(addr)", "false", "StateDB.AddressInAccessList"),
        (state, "revision{id, s.journal.length()}", "revision{id, 0}", "StateDB.Snapshot"),
        (state, "s.validRevisions[:idx]", "s.validRevisions[:idx+1]", "StateDB.RevertToSnapshot"),
        (obj, "if dirty {", "if !dirty {", "stateObject.GetState"),
        (journal, "i >= snapshot", "i > snapshot", "journal.revert"),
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
    print(f"Checked {len(variants)} changed tables and {len(guards)} shared call controls.")


def observe(node, work):
    files = {
        node / "core/zz_verified_flow_test.go": flow["HERE"] / "record_test.go",
        node / "core/zz_verified_stateful_test.go": prior["HERE"] / "record_test.go",
        node / "core/zz_verified_shared_test.go": HERE / "record_test.go",
        node / "core/state/zz_verified_shared.go": HERE / "revision.go",
    }
    if any(p.exists() for p in files):
        raise SystemExit("Existing shared call overlay path")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(p): str(s) for p, s in files.items()}}))
    rows = work / "SharedObserved.lean"
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^TestVMSharedProjection$", "./core",
    ], cwd=node, env={**os.environ, "GHOST_VM_SHARED": str(rows)}, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestVMSharedProjection (") != 1:
        raise SystemExit("Missing shared call test")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Changed shared call observations")


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review shared call pin after a change to {name}")
    work.mkdir()
    tool = build(node, work)
    subprocess.run([tool, node, work], check=True)
    changed = differences(work)
    if changed:
        raise SystemExit(f"Changed shared call projections {changed}")
    print(f"Checked {len(PINS)} pinned sources and {len(MODULES)} projections.")
    controls(node, work, tool)
    flow["prerequisites"](node, work)
    observe(node, work)


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
