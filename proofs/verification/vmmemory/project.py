"""Rebuild memory projections from the same Ghost profile as vmstack."""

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
PINS = {
    **runpy.run_path(str(STACK / "project.py"))["PINS"],
    "core/vm/common.go": "0682fb98add9054ecfba626414d9bb459c75d63fa966cef0f67dd28ece861de3",
    "core/vm/gas.go": "2ed9cf2455663193bb94497730a22501d66a3cbc58389cd3d04be4237d15025e",
    "core/vm/memory.go": "16823b0bd10f294481ddbd140247d025fe2d9f9e18c1a15af235b54d2b24e322",
    "common/math/integer.go": "5606c3db3a1049c695b72fa9050aca0df51eb079733d1951e51d0187d421f9db",
}
MODULES = {"VMRules": STACK, "VMTable": STACK, "MemRules": HERE, "MemTable": HERE}


def build(node, work):
    # Reuse the stack projection's AST, table and exact-source checks.
    # Its own checked Lean outputs must still be byte-for-byte identical.
    source = (STACK / "project.go").read_text()
    if source.count("func main() {") != 1:
        raise SystemExit("Review stack projection entry")
    (work / "profile.go").write_text(source.replace("func main() {", "func stackProjection() {"))
    shutil.copyfile(HERE / "project.go", work / "memory.go")
    tool = work / "project"
    subprocess.run(["go", "build", "-p=1", "-mod=readonly", "-o", tool,
                    work / "profile.go", work / "memory.go"], cwd=node, check=True)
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
    table = "core/vm/gas_table.go"
    sizes = "core/vm/memory_table.go"
    gas = "core/vm/gas.go"
    vm = "core/vm/interpreter.go"
    acl = "core/vm/operations_acl.go"
    math = "common/math/integer.go"
    size = "core/vm/common.go"
    mem = "core/vm/memory.go"
    cases = (
        (fees, "MemoryGas             uint64 = 3", "MemoryGas             uint64 = 4", "linear", "MemRules"),
        (fees, "QuadCoeffDiv          uint64 = 512", "QuadCoeffDiv          uint64 = 1024", "square", "MemRules"),
        (fees, "MaxCodeSize          uint64 = 24576", "MaxCodeSize          uint64 = 24575", "init", "MemRules"),
        (fees, "uint64(2600)", "uint64(2601)", "cold", "MemRules"),
        (fees, "CallValueTransferGas  uint64 = 9000", "CallValueTransferGas  uint64 = 9001", "value", "MemRules"),
        (table, "newMemSize > 0x1FFFFFFFE0", "newMemSize > 0x1FFFFFFFC0", "cap", "MemRules"),
        (sizes, "stack.Back(0), 1)", "stack.Back(0), 2)", "store", "MemTable"),
        (sizes, "calcMemSize64(stack.Back(5), stack.Back(6))",
         "calcMemSize64(stack.Back(6), stack.Back(5))", "output", "MemTable"),
        ("core/vm/jump_table.go", "makeGasLog(4)", "makeGasLog(3)", "events", "MemTable"),
    )
    guards = (
        (size, "if !l.IsUint64()", "if l.IsUint64()", "calcMemSize64"),
        (size, "if length64 == 0", "if length64 != 0", "calcMemSize64WithUint"),
        (size, "val < offset64", "val <= offset64", "calcMemSize64WithUint"),
        (size, "size > math.MaxUint64-31", "size > math.MaxUint64-30", "toWordSize"),
        (size, "(size + 31) / 32", "(size + 30) / 32", "toWordSize"),
        (math, "return lo, hi != 0", "return lo, hi == 0", "SafeMul"),
        (math, "return sum, carryOut != 0", "return sum, carryOut == 0", "SafeAdd"),
        (sizes, "stack.Back(1).Gt(mStart)", "stack.Back(1).Lt(mStart)", "memoryMcopy"),
        (table, "newMemSizeWords * newMemSizeWords", "newMemSizeWords * 2", "memoryGasCost"),
        (table, "square / vars.QuadCoeffDiv", "square * vars.QuadCoeffDiv", "memoryGasCost"),
        (table, "newTotalFee - mem.lastGasCost", "newTotalFee + mem.lastGasCost", "memoryGasCost"),
        (table, "mem.lastGasCost = newTotalFee", "mem.lastGasCost = fee", "memoryGasCost"),
        (table, "math.SafeMul(toWordSize(words), vars.CopyGas)", "math.SafeMul(words, vars.CopyGas)",
         "memoryCopierGas"),
        (table, "requestedSize, vars.LogDataGas", "requestedSize, vars.LogGas", "makeGasLog"),
        (table, "n*vars.LogTopicGas", "n*vars.LogDataGas", "makeGasLog"),
        (table, "(vars.InitCodeWordGas + vars.Keccak256WordGas)", "(vars.InitCodeWordGas)",
         "gasCreate2Eip3860"),
        (table, "transfersValue && evm.StateDB.Empty(address)", "transfersValue || evm.StateDB.Empty(address)",
         "gasCall"),
        (gas, "availableGas - availableGas/64", "availableGas - availableGas/63", "callGas"),
        (gas, "gas < callCost.Uint64()", "gas > callCost.Uint64()", "callGas"),
        (acl, "contract.UseGas(coldCost)", "contract.UseGas(0)", "makeCallVariantGasCallEIP2929"),
        (acl, "contract.Gas += coldCost", "contract.Gas -= coldCost", "makeCallVariantGasCallEIP2929"),
        (acl, "if warmAccess || err != nil", "if warmAccess && err != nil", "makeCallVariantGasCallEIP2929"),
        ("core/vm/contract.go", "if c.Gas < gas", "if c.Gas <= gas", "Contract.UseGas"),
        ("core/vm/contract.go", "c.Gas -= gas", "c.Gas += gas", "Contract.UseGas"),
        (vm, "math.SafeMul(toWordSize(memSize), 32)", "math.SafeMul(toWordSize(memSize), 31)",
         "EVMInterpreter.Run"),
        (vm, "err != nil || !contract.UseGas(dynamicCost)", "err != nil && !contract.UseGas(dynamicCost)",
         "EVMInterpreter.Run"),
        (vm, "if memorySize > 0 {", "if memorySize > 1 {", "EVMInterpreter.Run"),
        (vm, "mem.Resize(memorySize)", "mem.Resize(memorySize+32)", "EVMInterpreter.Run"),
        (mem, "size-uint64(m.Len())", "size+uint64(m.Len())", "Memory.Resize"),
        (mem, "m.store[src:src+len]", "m.store[src:src+len+1]", "Memory.Copy"),
        (mem, "m.store[offset : offset+size]", "m.store[offset : offset+size+1]", "Memory.GetPtr"),
        ("core/vm/instructions.go", "byte(val.Uint64())", "byte(off.Uint64())", "opMstore8"),
    )
    variants = [*cases, *((name, old, new, guard, None) for name, old, new, guard in guards)]
    for name, old, new, label, module in variants:
        source = changed / name
        data = source.read_text()
        if data.count(old) != 1:
            raise SystemExit(f"Review memory control in {name}: {old}")
        source.write_text(data.replace(old, new))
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
               node / "core/vm/ghost_vm_memory_test.go": HERE / "record_test.go"}
    if any(path.exists() for path in sources):
        raise SystemExit("Existing VM test overlay path")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(k): str(v) for k, v in sources.items()}}))
    rows = work / "MemObserved.lean"
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay, "-v",
        "-run", "^TestVMMemoryProjection$", "./core/vm",
    ], cwd=node, env={**os.environ, "GHOST_VM_MEMORY": str(rows)},
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestVMMemoryProjection (") != 1:
        raise SystemExit("Missing VM memory test")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Compiled interpreter observations changed")


def project(node, work):
    for path, digest in PINS.items():
        if sha256((node / path).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review memory projection after a change to {path}")
    work.mkdir()
    tool = build(node, work)
    subprocess.run([tool, node, work], check=True)
    changed = differences(work)
    if changed:
        raise SystemExit(f"Changed memory or stack projection {changed}")
    print(f"Checked {len(PINS)} pinned sources and all four shared and memory projections.")
    controls(node, work, tool)
    observe(node, work)


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
