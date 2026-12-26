"""Recover the Ghost creation instructions and compare compiled account executions."""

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
MODULES = {**flow["MODULES"], "CreateTable": HERE}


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
    op = "core/vm/instructions.go"
    host = "core/vm/evm.go"
    params = "params/vars/protocol_params.go"
    state = "core/state/statedb.go"
    obj = "core/state/state_object.go"
    variants = (
        (params, "CreateDataGas         uint64 = 200", "CreateDataGas         uint64 = 201", "deposit"),
        (params, "MaxCodeSize          uint64 = 24576", "MaxCodeSize          uint64 = 24575", "maximum"),
        (op, "gas -= gas / 64", "gas -= gas / 65", "reserve"),
        (host, "ret[0] == 0xEF", "ret[0] == 0xEE", "prefix"),
    )
    guards = (
        (op, "scope.Contract.Gas += returnGas", "scope.Contract.Gas += 1", "opCreate"),
        (op, "interpreter.returnData = res", "interpreter.returnData = nil", "opCreate2"),
        (op, "salt         = scope.Stack.pop()", "salt         = scope.Stack.peek()", "opCreate2"),
        (op, "suberr == ErrCodeStoreOutOfGas", "suberr != ErrCodeStoreOutOfGas", "opCreate"),
        (host, "nonce+1 < nonce", "nonce+1 <= nonce", "EVM.create"),
        (host, "SetNonce(caller.Address(), nonce+1)", "SetNonce(caller.Address(), nonce+2)", "EVM.create"),
        (host, "AddAddressToAccessList(address)", "AddAddressToAccessList(caller.Address())", "EVM.create"),
        (host, "GetNonce(address) != 0", "GetNonce(address) == 0", "EVM.create"),
        (host, "SetNonce(address, 1)", "SetNonce(address, 2)", "EVM.create"),
        (host, "contract.UseGas(createDataGas)", "contract.UseGas(0)", "EVM.create"),
        (host, "evm.StateDB.RevertToSnapshot(snapshot)", "evm.StateDB.RevertToSnapshot(0)", "EVM.create"),
        (host, "contract.UseGas(contract.Gas)", "contract.UseGas(0)", "EVM.create"),
        (state, "newObj.setBalance(prev.data.Balance)", "newObj.setBalance(nil)", "StateDB.CreateAccount"),
        (state, "stateObject.SetNonce(nonce)", "stateObject.SetNonce(nonce+1)", "StateDB.SetNonce"),
        (obj, "prev:    s.data.Nonce", "prev:    nonce", "stateObject.SetNonce"),
        (obj, "prevcode: prevcode", "prevcode: code", "stateObject.SetCode"),
    )
    for case in variants + guards:
        name, old, new, label = case
        path = changed / name
        data = path.read_text()
        variant = case in variants
        begin = 0
        if label.startswith("op"):
            begin = data.index("func " + label + "(")
        elif label == "EVM.create":
            begin = data.index("func (evm *EVM) create(")
        count = 2 if label == "reserve" else 1
        if data[begin:].count(old) < count:
            raise SystemExit(f"Missing control in {name}: {old}")
        path.write_text(data[:begin] + data[begin:].replace(old, new, count))
        dest = work / label if variant else changed
        dest.mkdir(exist_ok=True)
        result = subprocess.run([tool, changed, dest], text=True, capture_output=True, check=False)
        path.write_text(data)
        if variant:
            expect = {"CreateTable", "MemRules"} if label == "maximum" else {"CreateTable"}
            if result.returncode or differences(dest) != expect:
                raise SystemExit(f"Check changed projection {label}: {result.stderr}")
        elif result.returncode == 0 or f"VM stack projection: {label}" not in result.stderr:
            raise SystemExit(f"Check changed source {label}: {result.stderr}")
    print(f"Checked {len(variants)} changed tables and {len(guards)} creation controls.")


def observe(node, work):
    files = {
        node / "core/zz_verified_flow_test.go": flow["HERE"] / "record_test.go",
        node / "core/zz_verified_create_test.go": HERE / "record_test.go",
    }
    if any(p.exists() for p in files):
        raise SystemExit("Existing creation overlay path")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(p): str(s) for p, s in files.items()}}))
    rows = work / "CreateObserved.lean"
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^TestVMCreateProjection$", "./core",
    ], cwd=node, env={**os.environ, "GHOST_VM_CREATE": str(rows)}, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestVMCreateProjection (") != 1:
        raise SystemExit("Missing creation test")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Changed creation observations")


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review creation pin after a change to {name}")
    work.mkdir()
    tool = build(node, work)
    subprocess.run([tool, node, work], check=True)
    changed = differences(work)
    if changed:
        raise SystemExit(f"Changed creation projections {changed}")
    print(f"Checked {len(PINS)} pinned sources and {len(MODULES)} projections.")
    controls(node, work, tool)
    flow["prerequisites"](node, work)
    observe(node, work)


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
