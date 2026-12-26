"""Project the active Ghost instruction table and execute offline account frames."""

from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
calls = runpy.run_path(str(HERE.parent / "vmcalls/project.py"))
gas = runpy.run_path(str(HERE.parent / "gasfees/project.py"))
intrinsic = runpy.run_path(str(HERE.parent / "intrinsic/project.py"))
PINS = {
    "params/ghost/policy.go": "04c49d7dd0ec2dfd82eb4f0c818ae761353ffa787b7147852a6aeed7a34ca334",
    "core/vm/logger.go": "2329786af402f64373f841dbad0f927b195a9a9322c4e8ccd08b3c8551bd8e34",
    "core/types/log.go": "66814e96d565f73b4dd5b59b13b3e73a38a7f944833f0d2ccbd2efcc2fcb4105",
    "core/types/receipt.go": "62e98f2ac5bef9a2a53413b404585d75bc5a9a1e9fa9b7a1877c36efdf0dcda1",
}
for package in (calls, gas, intrinsic):
    for name, digest in package["PINS"].items():
        if PINS.setdefault(name, digest) != digest:
            raise SystemExit(f"Incompatible node pins for {name}")
MODULES = {**calls["MODULES"], "FlowTable": HERE}


def build(node, work):
    # Run all VM projectors in a single Go process on one recovered table.
    staged = []
    for package, entry in (("vmstack", "stackProjection"), ("vmmemory", "memoryProjection"),
                           ("vmcalls", "callProjection")):
        source = (HERE.parent / package / "project.go").read_text()
        if source.count("func main() {") != 1:
            raise SystemExit(f"Review projection entry {entry}")
        dest = work / f"{entry}.go"
        dest.write_text(source.replace("func main() {", f"func {entry}() {{"))
        staged.append(dest)
    for source in (HERE.parent / "vmcalls/storage.go", HERE / "project.go"):
        dest = work / source.name
        shutil.copyfile(source, dest)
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
    rates = "core/vm/gas.go"
    table = "core/vm/jump_table.go"
    params = "params/vars/protocol_params.go"
    op = "core/vm/instructions.go"
    vm = "core/vm/interpreter.go"
    eips = "core/vm/eips.go"
    acl = "core/vm/operations_acl.go"
    db = "core/state/statedb.go"
    env = "core/evm.go"
    tx = "core/state_transition.go"
    receipt = "core/state_processor.go"
    # Changes that should survive the Go projector and invalidate claims.
    variants = (
        (rates, "GasMidStep     uint64 = 8", "GasMidStep     uint64 = 9", "jump"),
        (rates, "GasSlowStep    uint64 = 10", "GasSlowStep    uint64 = 11", "branch"),
        (params, "ExpByteEIP158   uint64 = 50", "ExpByteEIP158   uint64 = 51", "exp"),
        (params, "SelfdestructGasEIP150        uint64 = 5000", "SelfdestructGasEIP150        uint64 = 5001", "release"),
        (params, "CreateBySelfdestructGas uint64 = 25000", "CreateBySelfdestructGas uint64 = 24999", "empty"),
        (params, "JumpdestGas   uint64 = 1", "JumpdestGas   uint64 = 2", "target"),
        (table, "execute:     opAdd,", "execute:     opSub,", "add"),
        (table, "execute:     opLt,", "execute:     opGt,", "less"),
        (table, "execute:     opSdiv,", "execute:     opSmod,", "signed"),
        (table, "execute:     opAddmod,", "execute:     opMulmod,", "wide"),
        (table, "execute:     opExtCodeSize,", "execute:     opExtCodeHash,", "account"),
        (table, "execute:     opOrigin,", "execute:     opCaller,", "origin"),
        (rates, "GasExtStep     uint64 = 20", "GasExtStep     uint64 = 21", "window"),
    )
    guards = (
        (op, "scope.Contract.Gas += returnGas", "scope.Contract.Gas += 0", "opCall"),
        (op, "scope.Contract.Gas += returnGas", "scope.Contract.Gas += 0", "opCallCode"),
        (op, "interpreter.returnData = ret", "interpreter.returnData = nil", "opDelegateCall"),
        (op, "interpreter.returnData = ret", "interpreter.returnData = nil", "opStaticCall"),
        (op, "temp.SetOne()", "temp.Clear()", "opCall"),
        (op, "temp.Clear()", "temp.SetOne()", "opDelegateCall"),
        (acl, "if !contract.UseGas(coldCost)", "if contract.UseGas(coldCost)",
         "makeCallVariantGasCallEIP2929"),
        (acl, "makeSelfdestructGasFn(false)", "makeSelfdestructGasFn(true)", "SELFDESTRUCT refund"),
        (acl, "evm.StateDB.Empty(address) &&", "!evm.StateDB.Empty(address) &&", "makeSelfdestructGasFn"),
        (acl, "gas += vars.CreateBySelfdestructGas", "gas += 0", "makeSelfdestructGasFn"),
        (op, "interpreter.evm.StateDB.SubBalance(scope.Contract.Address(), balance)",
         "interpreter.evm.StateDB.SubBalance(beneficiary.Bytes20(), balance)", "opSelfdestruct6780"),
        (op, "interpreter.evm.StateDB.AddBalance(beneficiary.Bytes20(), balance)",
         "interpreter.evm.StateDB.AddBalance(scope.Contract.Address(), balance)", "opSelfdestruct6780"),
        ("core/vm/frozen_policy.go", "!balance.IsZero() && ghost.IsRegisteredPolicy",
         "balance.IsZero() && ghost.IsRegisteredPolicy", "checkPolicyBeneficiary"),
        (db, "if stateObject.created {", "if !stateObject.created {", "StateDB.Selfdestruct6780"),
        (db, "stateObject.AddBalance(amount)", "stateObject.SubBalance(amount)", "StateDB.AddBalance"),
        ("core/state/state_object.go", "new(uint256.Int).Add(s.Balance(), amount)",
         "new(uint256.Int).Sub(s.Balance(), amount)", "stateObject.AddBalance"),
        ("core/state/state_object.go", "new(uint256.Int).Sub(s.Balance(), amount)",
         "new(uint256.Int).Add(s.Balance(), amount)", "stateObject.SubBalance"),
        (op, "exponent.Exp(&base, exponent)", "exponent.Exp(exponent, &base)", "opExp"),
        ("core/vm/gas_table.go", "stack.len()-2", "stack.len()-1", "gasExpEIP158"),
        ("core/vm/gas_table.go", "BitLen() + 7", "BitLen() + 6", "gasExpEIP158"),
        ("core/vm/gas_table.go", "math.SafeAdd(gas, vars.ExpGas)", "math.SafeAdd(gas, 0)", "gasExpEIP158"),
        (op, "int64(offset.Uint64()), int64(size.Uint64())",
         "int64(size.Uint64()), int64(offset.Uint64())", "opKeccak256"),
        (op, "size.SetBytes(interpreter.hasherBuf[:])", "size.Clear()", "opKeccak256"),
        ("core/vm/memory.go", "return m.store[offset : offset+size]", "return m.store[:size]", "Memory.GetPtr"),
        (op, "slot.Bytes20()", "slot.Bytes32()", "opBalance"),
        (op, "GetCodeSize(slot.Bytes20())", "GetCodeSize(scope.Contract.Address())", "opExtCodeSize"),
        (op, "if interpreter.evm.StateDB.Empty(address)", "if !interpreter.evm.StateDB.Empty(address)",
         "opExtCodeHash"),
        (op, "GetCodeHash(address)", "GetCodeHash(scope.Contract.Address())", "opExtCodeHash"),
        (op, "uint64CodeOffset = math.MaxUint64", "uint64CodeOffset = 0", "opExtCodeCopy"),
        (op, "uint64CodeOffset, length.Uint64()", "uint64CodeOffset, memOffset.Uint64()", "opExtCodeCopy"),
        (acl, "!evm.StateDB.AddressInAccessList(addr)", "evm.StateDB.AddressInAccessList(addr)",
         "gasEip2929AccountCheck"),
        (acl, "evm.StateDB.AddAddressToAccessList(addr)", "evm.StateDB.AddAddressToAccessList(contract.Address())",
         "gasExtCodeCopyEIP2929"),
        (db, "return so == nil || so.empty()", "return so == nil", "StateDB.Empty"),
        (db, "return stateObject.CodeSize()", "return 0", "StateDB.GetCodeSize"),
        (db, "return stateObject.Balance()", "return common.U2560", "StateDB.GetBalance"),
        (db, "return s.accessList.ContainsAddress(addr)", "return true", "StateDB.AddressInAccessList"),
        ("core/state/state_object.go", "s.data.Nonce == 0", "s.data.Nonce != 0", "stateObject.empty"),
        ("core/state/access_list.go", "al.addresses[address] = -1", "al.addresses[address] = 0",
         "accessList.AddAddress"),
        (vm, "in.returnData = nil", "in.returnData = input", "EVMInterpreter.Run"),
        (op, "end.Add(&dataOffset, &length)", "end.Add(&dataOffset, &dataOffset)", "opReturnDataCopy"),
        (op, "< end64", "<= end64", "opReturnDataCopy"),
        (op, "interpreter.returnData[offset64:end64]", "interpreter.returnData[:end64]", "opReturnDataCopy"),
        (op, "topics[i] = addr.Bytes32()", "topics[size-1-i] = addr.Bytes32()", "makeLog"),
        (op, "mStart.Uint64()", "mSize.Uint64()", "makeLog"),
        (op, "Address: scope.Contract.Address()", "Address: scope.Contract.Caller()", "makeLog"),
        ("core/vm/memory.go", "copy(cpy, m.store[offset:offset+size])", "copy(cpy, m.store[:size])",
         "Memory.GetCopy"),
        (db, "log.Index = s.logSize", "log.Index = 0", "StateDB.AddLog"),
        (db, "log.TxIndex = uint(s.txIndex)", "log.TxIndex = 0", "StateDB.AddLog"),
        (db, "s.logSize++", "s.logSize--", "StateDB.AddLog"),
        (db, "l.BlockHash = blockHash", "l.BlockHash = hash", "StateDB.GetLogs"),
        (receipt, "statedb.GetLogs(tx.Hash(), blockNumber.Uint64(), blockHash)",
         "statedb.GetLogs(tx.Hash(), 0, blockHash)", "applyTransaction"),
        (vm, "pc++", "pc--", "EVMInterpreter.Run"),
        (vm, "err == errStopToken", "err != errStopToken", "EVMInterpreter.Run"),
        (vm, "!contract.UseGas(dynamicCost)", "!contract.UseGas(cost)", "EVMInterpreter.Run"),
        (op, "return nil, errStopToken", "return nil, nil", "opStop"),
        ("core/vm/evm.go", "evm.abort.Store(true)", "evm.abort.Store(false)", "EVM.Cancel"),
        ("core/vm/evm.go", "return evm.abort.Load()", "return false", "EVM.Cancelled"),
        (op, "if interpreter.evm.abort.Load()", "if !interpreter.evm.abort.Load()", "opJump"),
        (op, "if interpreter.evm.abort.Load()", "if !interpreter.evm.abort.Load()", "opJumpi"),
        (op, "pos.Uint64() - 1", "pos.Uint64()", "opJump"),
        (op, "pos.Uint64() - 1", "pos.Uint64()", "opJumpi"),
        (op, "!cond.IsZero()", "cond.IsZero()", "opJumpi"),
        (op, "scope.Contract.Gas))", "scope.Contract.Gas + 1))", "opGas"),
        (op, "y.Add(&x, y)", "y.Sub(&x, y)", "opAdd"),
        (op, "if x.Lt(y)", "if x.Gt(y)", "opLt"),
        (op, "y.SDiv(&x, y)", "y.Div(&x, y)", "opSdiv"),
        (op, "y.SMod(&x, y)", "y.Mod(&x, y)", "opSmod"),
        (op, "z.IsZero()", "!z.IsZero()", "opAddmod"),
        (op, "z.MulMod(&x, &y, z)", "z.MulMod(&x, z, &y)", "opMulmod"),
        (op, "num.ExtendSign(num, &back)", "num.ExtendSign(&back, num)", "opSignExtend"),
        (op, "if x.Slt(y)", "if x.Lt(y)", "opSlt"),
        (op, "if x.Sgt(y)", "if x.Gt(y)", "opSgt"),
        (op, "shift.GtUint64(256)", "shift.GtUint64(255)", "opSAR"),
        (op, "value.SRsh(value, n)", "value.Rsh(value, n)", "opSAR"),
        (op, "scope.Contract.Caller().Bytes()", "scope.Contract.Address().Bytes()", "opCaller"),
        (op, "interpreter.evm.Origin.Bytes()", "interpreter.evm.Context.Coinbase.Bytes()", "opOrigin"),
        (op, "len(interpreter.returnData)", "len(scope.Contract.Input)", "opReturnDataSize"),
        (op, "upper - 256", "upper - 255", "opBlockhash"),
        (op, "num64 >= lower", "num64 > lower", "opBlockhash"),
        (op, "num64 < upper", "num64 <= upper", "opBlockhash"),
        (op, "interpreter.evm.Context.Difficulty", "interpreter.evm.Context.BlockNumber", "opDifficulty"),
        (op, "interpreter.evm.GasPrice", "interpreter.evm.Context.BaseFee", "opGasprice"),
        (eips, "GetBalance(scope.Contract.Address())", "GetBalance(scope.Contract.Caller())", "opSelfBalance"),
        (eips, "interpreter.evm.chainConfig.GetChainID()", "interpreter.evm.Context.BlockNumber", "opChainID"),
        (eips, "interpreter.evm.Context.BaseFee", "interpreter.evm.GasPrice", "opBaseFee"),
        (env, "beneficiary = *author", "beneficiary = header.Coinbase", "NewEVMBlockContext"),
        (env, "new(big.Int).Set(msg.GasPrice)", "new(big.Int).Set(msg.GasTipCap)", "NewEVMTxContext"),
        (env, "ref.Number.Uint64() - n - 1", "ref.Number.Uint64() - n", "GetHashFn"),
        (env, "cache = append(cache, header.ParentHash)", "cache = append(cache, lastKnownHash)", "GetHashFn"),
        (op, "shift.LtUint64(256)", "shift.LtUint64(255)", "opSHL"),
        (op, "getData(scope.Contract.Input, offset, 32)", "getData(scope.Contract.Input, offset, 31)",
         "opCallDataLoad"),
        (op, "getData(scope.Contract.Code, uint64CodeOffset", "getData(scope.Contract.Input, uint64CodeOffset",
         "opCodeCopy"),
        (op, "GetState(scope.Contract.Address(), hash)", "GetCommittedState(scope.Contract.Address(), hash)",
         "opSload"),
        (op, "return ret, ErrExecutionReverted", "return ret, errStopToken", "opRevert"),
        (eips, "GetTransientState(scope.Contract.Address(), hash)", "GetState(scope.Contract.Address(), hash)",
         "opTload"),
        (eips, "loc.Bytes32(), val.Bytes32()", "val.Bytes32(), loc.Bytes32()", "opTstore"),
        (acl, "!slotPresent", "slotPresent", "gasSLoadEIP2929"),
        (db, "al.AddSlot(el.Address, key)", "al.AddSlot(sender, key)", "StateDB.Prepare"),
        (db, "s.setTransientState(addr, key, value)", "s.setTransientState(addr, value, key)",
         "StateDB.SetTransientState"),
        (db, "return s.refund", "return 0", "StateDB.GetRefund"),
        (tx, "return result.Err != nil", "return result.Err == nil", "ExecutionResult.Failed"),
        (tx, "st.to(), msg.Data, st.gasRemaining, value", "st.to(), msg.Data, st.initialGas, value",
         "StateTransition.TransitionDb"),
        (receipt, "statedb.Finalise(eip161d)", "statedb.Finalise(false)", "applyTransaction"),
        (receipt, "*usedGas += result.UsedGas", "*usedGas -= result.UsedGas", "applyTransaction"),
        (receipt, "if result.Failed()", "if !result.Failed()", "applyTransaction"),
        (receipt, "receipt.GasUsed = result.UsedGas", "receipt.GasUsed = *usedGas", "applyTransaction"),
        ("core/types/receipt.go", "ReceiptStatusFailed = uint64(0)", "ReceiptStatusFailed = uint64(2)",
         "receipt statuses"),
    )
    for name, old, new, label in variants + guards:
        source = changed / name
        data = source.read_text()
        start = data.index(f"func {label}(") if label.startswith(("op", "makeLog", "gas", "applyTransaction")) else 0
        if old not in data[start:]:
            raise SystemExit(f"Missing control in {name}: {old}")
        source.write_text(data[:start] + data[start:].replace(old, new, 1))
        variant = (name, old, new, label) in variants
        dest = work / label if variant else changed
        dest.mkdir(exist_ok=True)
        result = subprocess.run([tool, changed, dest], text=True, capture_output=True, check=False)
        source.write_text(data)
        if variant:
            if result.returncode or differences(dest) != {"FlowTable"}:
                raise SystemExit(f"Expected just FlowTable to change for {label}\n{result.stderr}")
        elif result.returncode == 0 or f"VM stack projection: {label}" not in result.stderr:
            raise SystemExit(f"Unexpected result for {old}\n{result.stderr}")
    print(f"Checked {len(variants)} changed tables and {len(guards)} handler and processor controls.")


def observe(node, work):
    target = node / "core/zz_verified_flow_test.go"
    if target.exists():
        raise SystemExit("Existing VM flow test overlay path")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "record_test.go")}}))
    rows = work / "FlowObserved.lean"
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^TestVMFlowProjection$", "./core",
    ], cwd=node, env={**os.environ, "GHOST_VM_FLOW": str(rows)}, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestVMFlowProjection (") != 1:
        raise SystemExit("Missing flow test")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Changed compiled flow observations")


def prerequisites(node, work):
    snapshots = work / "snapshot"
    snapshots.mkdir()
    calls["rollback"]["extract"](node, snapshots)
    fees = work / "fees"
    fees.mkdir()
    gas["extract"](node, fees)
    shutil.copyfile(fees / "GasRules.lean", work / "GasRules.lean")
    # Rebuild just the intrinsic gas AST, without its independent fixture suite.
    stage = work / "intrinsic"
    stage.mkdir()
    tool = stage / "project"
    subprocess.run(["go", "build", "-p=1", "-o", tool, intrinsic["HERE"] / "project.go"],
                   check=True, env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
    rules = subprocess.check_output([tool, node])
    if rules != (intrinsic["HERE"] / "IntrinsicRules.lean").read_bytes():
        raise SystemExit("Intrinsic gas projection changed")
    (work / "IntrinsicRules.lean").write_bytes(rules)
    intrinsic["controls"](tool, node, stage, rules)


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review execution projection after a change to {name}")
    work.mkdir()
    tool = build(node, work)
    subprocess.run([tool, node, work], check=True)
    changed = differences(work)
    if changed:
        raise SystemExit(f"Changed VM projections {changed}")
    print(f"Checked {len(PINS)} pinned sources and all seven VM projections.")
    controls(node, work, tool)
    prerequisites(node, work)
    observe(node, work)


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
