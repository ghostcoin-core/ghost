"""Rebuild CALL and SSTORE rules and execute pinned in-memory Go comparisons."""

from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
STACK = HERE.parent / "vmstack"
MEMORY = HERE.parent / "vmmemory"
memory = runpy.run_path(str(MEMORY / "project.py"))
rollback = runpy.run_path(str(HERE.parent / "rollback/project.py"))
PINS = {**memory["PINS"], **rollback["PINS"]}
MODULES = {**memory["MODULES"], "CallRules": HERE, "StoreRules": HERE}


def build(node, work):
    # Use exactly the same recovered Ghost opcode table and pricing.
    staged = []
    for root, entry in ((STACK, "stackProjection"), (MEMORY, "memoryProjection")):
        source = (root / "project.go").read_text()
        if source.count("func main() {") != 1:
            raise SystemExit(f"Review projection entry {entry}")
        dest = work / f"{entry}.go"
        dest.write_text(source.replace("func main() {", f"func {entry}() {{"))
        staged.append(dest)
    for name in ("project.go", "storage.go"):
        dest = work / name
        shutil.copyfile(HERE / name, dest)
        staged.append(dest)
    tool = work / "project"
    subprocess.run(["go", "build", "-p=1", "-mod=readonly", "-o", tool, *staged],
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
    fees = "params/vars/protocol_params.go"
    evm = "core/vm/evm.go"
    op = "core/vm/instructions.go"
    vm = "core/vm/interpreter.go"
    contract = "core/vm/contract.go"
    acl = "core/vm/operations_acl.go"
    db = "core/state/statedb.go"
    # The five depth/revert checks include CREATE. Change only the four
    # call-family sites. The projector rejects inconsistent variants.
    cases = (
        (fees, "CallCreateDepth       uint64 = 1024", "CallCreateDepth       uint64 = 1023",
         1, "depth", "CallRules"),
        (fees, "CallStipend           uint64 = 2300", "CallStipend           uint64 = 2301",
         1, "stipend", "CallRules"),
        (evm, "evm.depth > int(vars.CallCreateDepth)", "evm.depth >= int(vars.CallCreateDepth)",
         4, "comparison", "CallRules"),
        (evm, "if err != ErrExecutionReverted {", "if err != nil {", 4, "burn", "CallRules"),
        (op, "if err == nil || err == ErrExecutionReverted {", "if err == nil {",
         4, "return", "CallRules"),
        (fees, "TxAccessListStorageKeyGas uint64 = 1900", "TxAccessListStorageKeyGas uint64 = 1901",
         1, "clear", "StoreRules"),
        (fees, "SstoreSentryGasEIP2200            uint64 = 2300", "SstoreSentryGasEIP2200            uint64 = 2301",
         1, "sentry", "StoreRules"),
    )
    guards = (
        (vm, "in.evm.depth++", "in.evm.depth--", "EVMInterpreter.Run"),
        (vm, "in.evm.depth--", "in.evm.depth++", "EVMInterpreter.Run"),
        (vm, "readOnly && !in.readOnly", "readOnly && in.readOnly", "EVMInterpreter.Run"),
        (vm, "in.readOnly = false", "in.readOnly = true", "EVMInterpreter.Run"),
        (op, "interpreter.readOnly && !value.IsZero()", "interpreter.readOnly && value.IsZero()", "opCall"),
        (op, "!interpreter.evm.frozenCallAllowed(toAddr)", "interpreter.evm.frozenCallAllowed(toAddr)", "opCall"),
        (op, "gas += vars.CallStipend", "gas -= vars.CallStipend", "opCall"),
        (op, "scope.Contract.Gas += returnGas", "scope.Contract.Gas -= returnGas", "opCall"),
        (op, "scope.Memory.Set(retOffset.Uint64(), retSize.Uint64(), ret)",
         "scope.Memory.Set(retSize.Uint64(), retOffset.Uint64(), ret)", "opCall"),
        (op, "interpreter.evm.CallCode(scope.Contract, toAddr, args, gas, &value)",
         "interpreter.evm.CallCode(scope.Contract, toAddr, args, 0, &value)", "opCallCode"),
        (op, "interpreter.evm.DelegateCall(scope.Contract, toAddr, args, gas)",
         "interpreter.evm.DelegateCall(scope.Contract, toAddr, nil, gas)", "opDelegateCall"),
        (op, "interpreter.evm.StaticCall(scope.Contract, toAddr, args, gas)",
         "interpreter.evm.StaticCall(scope.Contract, toAddr, args, 0)", "opStaticCall"),
        ("core/vm/memory.go", "m.store[offset:offset+size], value", "m.store[offset:offset+size-1], value", "Memory.Set"),
        (contract, "c.value = parent.value", "c.value = nil", "Contract.AsDelegate"),
        (contract, "c.CallerAddress = parent.CallerAddress", "c.CallerAddress = parent.Address()", "Contract.AsDelegate"),
        (contract, "c.Gas = gas", "c.Gas = gas + 1", "NewContract"),
        (evm, "interpreter.Run(contract, input, readOnly)", "interpreter.Run(contract, input, false)", "run"),
        (evm, "return nil, gas, ErrDepth", "return nil, 0, ErrDepth", "EVM.Call"),
        (evm, "return nil, gas, ErrInsufficientBalance", "return nil, 0, ErrInsufficientBalance", "EVM.Call"),
        (evm, "return nil, gas, ErrPolicyValue", "return nil, 0, ErrPolicyValue", "EVM.Call"),
        (evm, "if !evm.StateDB.Exist(addr)", "if evm.StateDB.Exist(addr)", "EVM.Call"),
        (evm, "evm.Context.Transfer(evm.StateDB, caller.Address(), addr, value)",
         "evm.Context.Transfer(evm.StateDB, addr, caller.Address(), value)", "EVM.Call"),
        (evm, "evm.StateDB.RevertToSnapshot(snapshot)", "evm.StateDB.RevertToSnapshot(snapshot+1)", "EVM.Call"),
        (evm, "gas = contract.Gas", "gas = contract.Gas - 1", "EVM.Call"),
        (evm, "NewContract(caller, AccountRef(caller.Address()), value, gas)",
         "NewContract(caller, AccountRef(addrCopy), value, gas)", "EVM.CallCode"),
        (evm, ".AsDelegate()", "", "EVM.DelegateCall"),
        (evm, "evm.StateDB.AddBalance(addr, new(uint256.Int))",
         "evm.StateDB.AddBalance(caller.Address(), new(uint256.Int))", "EVM.StaticCall"),
        (evm, "run(evm, contract, input, true)", "run(evm, contract, input, false)", "EVM.StaticCall"),
        (acl, "contract.Gas <= vars.SstoreSentryGasEIP2200",
         "contract.Gas < vars.SstoreSentryGasEIP2200", "makeGasSStoreFunc"),
        (acl, "evm.StateDB.SubRefund(clearingRefund)", "evm.StateDB.AddRefund(clearingRefund)", "makeGasSStoreFunc"),
        (acl, "if original == current", "if original != current", "makeGasSStoreFunc"),
        (acl, "if original == value", "if original != value", "makeGasSStoreFunc"),
        (acl, "cost + (vars.SstoreResetGasEIP2200 - vars.ColdSloadCostEIP2929)",
         "cost + vars.SstoreResetGasEIP2200", "makeGasSStoreFunc"),
        (op, "loc.Bytes32(), val.Bytes32()", "val.Bytes32(), loc.Bytes32()", "opSstore"),
        (db, "if gas > s.refund", "if gas >= s.refund", "StateDB.SubRefund"),
        (db, "s.refund += gas", "s.refund -= gas", "StateDB.AddRefund"),
        (db, "s.refund -= gas", "s.refund += gas", "StateDB.SubRefund"),
    )
    variants = [*cases, *((n, old, new, 1, fn, None) for n, old, new, fn in guards)]
    for name, old, new, count, label, module in variants:
        source = changed / name
        data = source.read_text()
        start = data.index(f"func {label}(") if name == op and label.startswith("op") else 0
        if data[start:].count(old) < count:
            raise SystemExit(f"Review call control in {name}: {old}")
        source.write_text(data[:start] + data[start:].replace(old, new, count))
        dest = work / label if module else changed
        dest.mkdir(exist_ok=True)
        result = subprocess.run([tool, changed, dest], text=True, capture_output=True, check=False)
        source.write_text(data)
        if module:
            if result.returncode or differences(dest) != {module}:
                raise SystemExit(f"Expected just {module} to change for {label}\n{result.stderr}")
        elif result.returncode == 0 or f"VM stack projection: {label}" not in result.stderr:
            raise SystemExit(f"Unexpected control result for {old}\n{result.stderr}")
    print(f"Checked {len(variants)} modified sources including {len(cases)} different projections.")


def observe(node, work):
    sources = {node / "core/vm/ghost_vm_stack_test.go": STACK / "record_test.go",
               node / "core/vm/ghost_vm_calls_test.go": HERE / "record_test.go"}
    if any(path.exists() for path in sources):
        raise SystemExit("Existing VM test overlay path")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(k): str(v) for k, v in sources.items()}}))
    rows = work / "CallObserved.lean"
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay, "-v",
        "-run", "^TestVMCallsProjection$", "./core/vm",
    ], cwd=node, env={**os.environ, "GHOST_VM_CALLS": str(rows)},
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestVMCallsProjection (") != 1:
        raise SystemExit("Missing VM calls test")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Compiled interpreter or StateDB observations changed")


def project(node, work):
    for path, digest in PINS.items():
        if sha256((node / path).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review call projection after a change to {path}")
    work.mkdir()
    tool = build(node, work)
    subprocess.run([tool, node, work], check=True)
    changed = differences(work)
    if changed:
        raise SystemExit(f"Changed call, storage, memory or stack projection {changed}")
    print(f"Checked {len(PINS)} pinned sources and all six VM projections.")
    snapshots = work / "snapshot"
    snapshots.mkdir()
    rollback["extract"](node, snapshots)
    controls(node, work, tool)
    observe(node, work)


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
