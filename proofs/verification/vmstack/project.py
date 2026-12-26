"""Extract the Ghost opcode profile, then compare real frame observations."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/vm/stack.go": "33b6f04bd59cdf1b7a9a7299f9708525c65e9709c7793496ebadc3df2863ef24",
    "core/vm/stack_table.go": "8ef84f6f9fde3d5dbdad15fe41f3bc0f42cfa5f86745a748e773555ee5a84b3f",
    "core/vm/instructions.go": "133b3fd26eee6e388b5f676fb9be03bad3363c2e6e59ca69009a3099f091e3e4",
    "core/vm/eips.go": "c6af85790cd97b8976dd0de19bb6c28eba7ad4acbcbc2965fb7453ef9f6eaf49",
    "core/vm/jump_table.go": "25b1de088e3369517dc937df5a45a45de145decaba6ddddf0307871d6bc90ea3",
    "core/vm/opcodes.go": "bf4601b9d06d093b3baefafb3ff9216f46f29c8dbd5280142581640f96d31a90",
    "core/vm/interpreter.go": "b21bc63a8c311f06af50af1f5f1c2c74eaa070767134907b05ee0feaacfdd79e",
    "core/vm/contract.go": "fb00ea0cdc9f2a27d3149602e3fa9bee48092a98d0ca9ffaef881d23f33abe12",
    "core/vm/frozen_policy.go": "904f42a71413dfaf2772cd048096146c445cbef966282a352a825b8d59a72f54",
    "core/vm/gas_table.go": "bf4ef2e04949d028b5ecaa8df0e1a210b11ad9e19298cfeb807837cf4ce29f47",
    "core/vm/memory_table.go": "e2ae3040b26ef1446c1148693ab0b4cb2394dfda2faccd60631a36c784065234",
    "core/vm/operations_acl.go": "73c8c8012af563845332169536aec08f3375b6be3048d888e754854508a44faa",
    "core/vm/analysis.go": "9000c4a30db3e59ac921147034a860f07d7412628c805fed04bcd2a2ae6cadf9",
    "core/vm/evm.go": "b7120a2b152501fd557ab7191aaf9a1875dfa5b6cd38e7e920322d9c23081587",
    "core/vm/errors.go": "2330d6c1fca7d3cab06621d317cf1574d0937c6a43a1dd5dfa9c1547dfef0ac1",
    "common/bytes.go": "c537238baf74dc4a2953d8f5c8a5b3e9add255cddc6da1cc660aac309e1f7f7e",
    "params/vars/protocol_params.go": "508450c5dc472d2485699a045ded55a259695db9c3176cd3129a2abcca0dd292",
    "params/ghost/internalnet.go": "dd60ebf403086820fbe6f6fd5cb9c76841882a27916151033af0de83b6fa732f",
    "params/ghost/testnet.go": "dac348cfb964872a8dc7d06ecb41575e46bfb86016e404db931f4d3214e16ef8",
    "params/ghost/profile.go": "25b853c1d119e1aac4d7b79531176941eb8729161b0d2e5e2e743c853888306a",
}
MODULES = ("VMRules", "VMTable")


def controls(node, work, tool):
    changed = work / "modified"
    for name in PINS:
        dest = changed / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes((node / name).read_bytes())

    stack = "core/vm/stack.go"
    limits = "core/vm/stack_table.go"
    interp = "core/vm/interpreter.go"
    instr = "core/vm/instructions.go"
    jump = "core/vm/jump_table.go"
    scan = "core/vm/analysis.go"
    # Each mutation either trips its own syntax check, or produces an
    # isolated modified module for a separate Lean decision in check.py.
    cases = (
        (interp, "sLen < operation.minStack", "sLen <= operation.minStack", "low", "VMRules"),
        (interp, "sLen > operation.maxStack", "sLen >= operation.maxStack", "high", "VMRules"),
        (scan, "uint16(0b111)", "uint16(0b110)", "mask", "VMRules"),
        (instr, "\n\tscope.Stack.pop()\n\treturn nil, nil", "\n\tscope.Stack.peek()\n\treturn nil, nil",
         "pop", "VMTable"),
        (jump, "makeDup(16)", "makeDup(15)", "dup", "VMTable"),
        (jump, "makeSwap(16)", "makeSwap(15)", "swap", "VMTable"),
        ("core/vm/gas_table.go", "gasCallDataCopy   = memoryCopierGas(2)",
         "gasCallDataCopy   = memoryCopierGas(3)", "gas", "VMTable"),
        ("core/vm/memory_table.go", "stack.Back(0), 1)", "stack.Back(2), 1)", "memory", "VMTable"),
    )
    guards = (
        (limits, "int(vars.StackLimit) + pop - push", "int(vars.StackLimit) + push - pop", "maxStack"),
        (limits, "return minStack(n, n+1)", "return minStack(n+1, n+1)", "minDupStack"),
        (limits, "return maxStack(n, n)", "return maxStack(n, n+1)", "maxSwapStack"),
        (stack, "append(st.data, *d)", "append(st.data, *d, *d)", "Stack.push"),
        (stack, "st.data[:len(st.data)-1]", "st.data[:len(st.data)-2]", "Stack.pop"),
        (stack, "st.len()-n-1]", "st.len()-n]", "Stack.Back"),
        (stack, "st.push(&st.data[st.len()-n])", "st.push(&st.data[st.len()-1])", "Stack.dup"),
        (stack, "st.data[st.len()-n], st.data[st.len()-1]",
         "st.data[st.len()-n], st.data[st.len()-2]", "Stack.swap"),
        (interp, "contract.frozen && (frozenOpcodes", "contract.frozen || (frozenOpcodes", "EVMInterpreter.Run"),
        (interp, "required: operation.minStack", "required: operation.maxStack", "EVMInterpreter.Run"),
        (interp, "limit: operation.maxStack", "limit: operation.minStack", "EVMInterpreter.Run"),
        (interp, "!in.evm.frozenExtcodeAllowed(addr)", "in.evm.frozenExtcodeAllowed(addr)", "EVMInterpreter.Run"),
        (interp, "operation.memorySize(stack)", "operation.memorySize(nil)", "EVMInterpreter.Run"),
        (interp, "\n\t\tpc++", "\n\t\tpc += 2", "EVMInterpreter.Run"),
        (jump, "maxDupStack(16)", "maxDupStack(15)", "min/max mismatch"),
        (jump, "makePush(32, 32)", "makePush(32, 31)", "push width"),
        (instr, "new(uint256.Int).SetUint64(*pc)", "new(uint256.Int).SetUint64(*pc + 1)", "opPc"),
        (instr, "if *pc < codeLen", "if *pc <= codeLen", "opPush1"),
        (instr, "startMin+pushByteSize < endMin", "startMin+pushByteSize > endMin", "makePush"),
        (instr, "*pc += size", "*pc += size + 1", "makePush"),
        (instr, "if !cond.IsZero()", "if cond.IsZero()", "opJumpi"),
        (instr, "size++\n\treturn func", "size--\n\treturn func", "makeSwap"),
        (instr, "for i := 0; i < size; i++", "for i := 0; i <= size; i++", "makeLog"),
        ("core/vm/contract.go", "udest >= uint64(len(c.Code))", "udest > uint64(len(c.Code))",
         "Contract.validJumpdest"),
        ("core/vm/contract.go", "n < uint64(len(c.Code))", "n <= uint64(len(c.Code))", "Contract.GetOp"),
        (scan, "if int8(op) < int8(PUSH1)", "if int8(op) <= int8(PUSH1)", "codeBitmapInternal"),
        (scan, "numbits -= 16", "numbits -= 15", "codeBitmapInternal"),
        (scan, "bits[pos/8] |= byte(a)", "bits[pos/8] = byte(a)", "bitvec.setN"),
        (scan, "if b := byte(a >> 8)", "if b := byte(a >> 7)", "bitvec.setN"),
        (scan, ">> (pos % 8)) & 1", ">> (pos % 8)) & 2", "bitvec.codeSegment"),
        (scan, "bits[pos/8+2] = ^a", "bits[pos/8+2] = a", "bitvec.set16"),
        (scan, "len(code)/8+1+4", "len(code)/8+1+3", "codeBitmap"),
        ("common/bytes.go", "copy(padded, slice)", "copy(padded[1:], slice)", "RightPadBytes"),
    )
    variants = [*cases, *((name, old, new, guard, None) for name, old, new, guard in guards)]
    for name, old, new, label, module in variants:
        source = changed / name
        data = source.read_text()
        if data.count(old) != 1:
            raise SystemExit(f"Review VM control in {name}: {old}")
        source.write_text(data.replace(old, new))
        dest = work / label if module else changed
        dest.mkdir(exist_ok=True)
        result = subprocess.run([tool, changed, dest], text=True, capture_output=True, check=False)
        source.write_text(data)
        if module:
            if result.returncode:
                raise SystemExit(f"Failed to project changed {label}\n{result.stderr}")
            changed_names = {m for m in MODULES if
                             (dest / f"{m}.lean").read_bytes() != (HERE / f"{m}.lean").read_bytes()}
            if changed_names != {module}:
                raise SystemExit(f"Expected just {module} to change for {label}")
        elif result.returncode == 0 or f"VM stack projection: {label}" not in result.stderr:
            raise SystemExit(f"Unexpected result for {old}\n{result.stderr}")
    print(f"Checked {len(variants)} changed sources, including {len(cases)} changed projections.")


def project(node, work):
    for path, digest in PINS.items():
        if sha256((node / path).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review VM projection after a change to {path}")
    work.mkdir()
    tool = work / "project"
    subprocess.run(["go", "build", "-p=1", "-mod=readonly", "-o", tool, HERE / "project.go"],
                   cwd=node, check=True)
    subprocess.run([tool, node, work], check=True)
    for name in MODULES:
        source = f"{name}.lean"
        if (work / source).read_bytes() != (HERE / source).read_bytes():
            raise SystemExit(f"Changed VM projection {name}")
    print(f"Checked {len(PINS)} sources and both VM projections.")
    controls(node, work, tool)

    target = node / "core/vm/ghost_vm_stack_test.go"
    if target.exists():
        raise SystemExit("Existing VM overlay path")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "record_test.go")}}))
    rows = work / "VMObserved.lean"
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay, "-v",
        "-run", "^TestVMStackProjection$", "./core/vm",
    ], cwd=node, env={**os.environ, "GHOST_VM_STACK": str(rows)},
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestVMStackProjection (") != 1:
        raise SystemExit("Missing VM stack probe")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Compiled VM stack observations changed")


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
